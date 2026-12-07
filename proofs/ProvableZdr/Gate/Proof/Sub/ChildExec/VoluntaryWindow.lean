import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ChildOutcome

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser Contracts.Attempt Sub.PhaseWindows

/-- The kernel can publish a voluntary child exit only when its fork has already
committed an exec or completed a successful marker write as its first outcome. -/
def VoluntaryOrigin (tid : Tid) (status : PipeId) (suffix : List Edge) : Prop :=
  ∀ before e rest, suffix = before ++ e :: rest → ∀ code,
    Event.exit tid.toProcessId (.exited code) ∈ e.events →
    firstPreExecOutcome tid status before = some .execCommitted ∨
      firstPreExecOutcome tid status before = some .markerWritten

private theorem quiet_prefix {tid status} {a b : List Edge}
    (quiet : ∀ e ∈ a ++ b, preExecObservation tid status e = none) :
    firstPreExecOutcome tid status a = none :=
  List.findSome?_eq_none_iff.mpr fun e mem => quiet e (List.mem_append_left _ mem)

/-- The strict prefix in the origin handles an exit on the first observation
edge. After a failed reporter write, that observation persists on every prefix. -/
theorem noVoluntaryWindows_of_origin {tid status suffix} (orig : VoluntaryOrigin tid status suffix) :
    OutcomeWindows (NoVoluntaryExit tid) tid status suffix := by
  have quietPart {a b : List Edge} (split : suffix = a ++ b)
      (quiet : ∀ x ∈ a, preExecObservation tid status x = none) : NoVoluntaryExit tid a := by
    intro e mem code exit_
    obtain ⟨pre,post,rfl⟩ := List.append_of_mem mem
    have done_ := orig pre e (post ++ b) (by simpa using split) code exit_
    have quiet' := quiet_prefix (a := pre) (b := e :: post) quiet
    rcases done_ with h | h <;> rw [quiet'] at h <;> contradiction
  refine ⟨fun none_ => quietPart (b := []) (by simp) (List.findSome?_eq_none_iff.mp none_),?_,?_⟩
  · intro early edge rest o cut quiet _ e mem code exit_
    rcases List.mem_append.mp mem with before | last
    · exact quietPart cut quiet e before code exit_
    · obtain rfl := List.mem_singleton.mp last
      have quiet' : firstPreExecOutcome tid status early = none := List.findSome?_eq_none_iff.mpr quiet
      rcases orig early e rest cut code exit_ with h | h <;> rw [quiet'] at h <;> contradiction
  · intro early edge rest cut quiet failed e mem code exit_
    obtain ⟨pre,post,rfl⟩ := List.append_of_mem mem
    have first : firstPreExecOutcome tid status (early ++ [edge]) = some .reporterBlocked :=
      (firstPreExecOutcome_snoc (List.findSome?_eq_none_iff.mpr quiet) edge).trans failed
    have stable := firstPreExecOutcome_append first pre
    have split : suffix = ((early ++ [edge]) ++ pre) ++ e :: post := by simpa using cut
    rcases orig _ e post split code exit_ with h | h <;> rw [stable] at h <;> contradiction

theorem noVoluntaryExits_of_origin
    (orig : AtFork fun _ _ tid status _ _ suffix => VoluntaryOrigin tid status suffix) : NoVoluntaryExits :=
  fun inv row emitted child pipe cut called who nr res =>
    noVoluntaryWindows_of_origin (orig inv row emitted child pipe cut called who nr res)

end ProvableZdr.Gate.Proof.Sub.ChildExec
