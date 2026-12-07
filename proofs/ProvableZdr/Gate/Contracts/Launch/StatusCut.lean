import ProvableZdr.Gate.Contracts.Launch.MarkerControl
import ProvableZdr.Gate.Contracts.Launch.StatusHandler
import ProvableZdr.Gate.Contracts.CallSetup.Joint

namespace ProvableZdr.Gate.Proof.MarkerHistory
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls

/-- The predecessor of an indexed edge in a joint path ends at its source,
including when the two decisions belong to different processes. -/
private theorem previous {s edges t j} {e : Edge} (path : CallSetup.DispatcherPath s edges t)
    (atEdge : edges[j+1]? = some e) : ∃ prev, edges[j]? = some prev ∧ prev.after = e.before := by
  induction path generalizing j with
  | nil => simp at atEdge
  | cons _ _ rest ih =>
    cases j with
    | zero =>
      cases rest with
      | nil => simp at atEdge
      | cons => cases atEdge; exact ⟨_,rfl,rfl⟩
    | succ j => exact ih atEdge

theorem stateAt_read {s suffix tail t j} {e : Edge} (path : CallSetup.DispatcherPath s (suffix ++ tail) t)
    (atEdge : suffix[j]? = some e) :
    stateAt s suffix j = e.before ∧ stateAt s suffix (j+1) = e.after := by
  refine ⟨?_,by simp [stateAt,atEdge]⟩
  cases j with
  | zero =>
    cases suffix with
    | nil => simp at atEdge
    | cons x xs => cases path; cases atEdge; rfl
  | succ j =>
    have bound := (List.getElem?_eq_some_iff.mp atEdge).1
    obtain ⟨prev,atPrev,last⟩ := previous path ((List.getElem?_append_left (by omega)).trans atEdge)
    rw [List.getElem?_append_left (by omega)] at atPrev
    simpa [stateAt,atPrev] using last

end ProvableZdr.Gate.Proof.MarkerHistory
