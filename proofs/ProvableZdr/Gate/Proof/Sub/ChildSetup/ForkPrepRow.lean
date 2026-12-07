import ProvableZdr.Gate.Proof.Sub.ChildSetup.ForkPrepSpans

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Sub.Kept

/-- An archived row supplies the observations at every intermediate state. A quiet
preparation region therefore retains its pipe descriptions, queues and attempt record
from the anchor state through the endpoint. -/
theorem prepKeeps_from_anchor {r : Row} {h s w pre e rest ctx}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (cut : h = pre ++ e :: rest) (sel : Control.selected e.before)
    (anchor : ∃ p ∈ r.anchors, onSpan pre (ThreadContext.capture e.before) p)
    (stay : ∀ mid x tail, rest = mid ++ x :: tail → ∀ c, Here x.before c →
      ReleasePC.reached c.RIP.toNat = true → ∃ p ∈ r.live ++ r.anchors, onSpan (pre ++ e :: mid) c p)
    (here : Here s ctx) (live : ∃ p ∈ r.live, onSpan h ctx p)
    (stage : Launch.PrepStage pre e.before) (quiet : PrepSpansQuiet (r.live ++ r.anchors))
    (offExit : ∀ p ∈ r.live ++ r.anchors, ∀ n ∈ [0x405df7,0x405e01,0x4036db], p.has n = false) :
    PrepKeeps pre h e.before s := by
  obtain ⟨step,path⟩ := last_segment (cut ▸ inv.reached)
  have full : DispatcherPath e.before (e :: rest) s := by
    cases e; exact .cons step (fun _ => trivial) path
  apply prepKeeps_on_spans inv src cut full stage quiet offExit
  · intro x mem c hx reached
    rcases List.mem_cons.mp mem with rfl | later
    · obtain ⟨p,m,on⟩ := anchor
      rw [Here.unique hx (here_capture sel)]
      exact ⟨p,List.mem_append_right _ m,has_of_on on⟩
    · obtain ⟨mid,tail,split⟩ := List.append_of_mem later
      obtain ⟨p,m,on⟩ := stay mid x tail split c hx reached
      exact ⟨p,m,has_of_on on⟩
  · intro c hs _
    obtain ⟨p,m,on⟩ := live
    rw [Here.unique hs here]
    exact ⟨p,List.mem_append_left _ m,has_of_on on⟩

end ProvableZdr.Gate.Proof.Sub.ChildSetup
