import ProvableZdr.Gate.Proof.Release
import ProvableZdr.Gate.Contracts.Reply.Reservation

namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate Proof LinuxUser

/-- The release site which first reserves a REP must be the REP writer.
This also covers an entire REP parsed on that same edge. -/
private theorem owner_of_added {h : List Edge} {e : Edge} {w : Cursor} {f : Frame}
    (inv : Invariant installed h e.before w)
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    (parent : e.actor = some pid1) (tag : f.kind = 0x82)
    (fresh : f ∉ planned installed h w)
    (added : ∀ v, Effect installed h w e v → f ∈ planned installed (h ++ [e]) v)
    (branch : GateCase (siteAt h e.before)) : siteAt h e.before = .reply := by
  obtain ⟨s,d,u,es⟩ := e
  have who : actor s d = some pid1 := by cases d <;> exact parent
  have ordinary : NetworkDecision d = false := by cases d <;> first | rfl | contradiction
  have gate : engineTurn s d = false := by simp [engineTurn,who]
  have source : gateSite h s d = siteAt h s := by simp [gateSite,who]
  have result := branch h s w d inv ordinary gate source
  unfold GatePost at result
  rw [step] at result
  obtain ⟨v,effect,plan,_⟩ := result
  have present : f ∈ planned installed (h ++ [⟨s,d,u,es⟩]) v :=
    added v effect
  obtain same | ⟨next,equal,kind⟩ := plan
  · exact (fresh (same ▸ present)).elim
  · rw [equal,List.mem_append] at present
    have eq := List.mem_singleton.mp (present.resolve_left fresh)
    rw [← eq,tag] at kind
    have identify (site : Site) : site.output = some 0x82 → site = .reply := by
      cases site <;> simp [Site.output]
    exact identify _ kind

/-- The release site which first reserves a REP must be the REP writer.
This also covers an entire REP parsed on that same edge. -/
theorem owner_of_new_plan {h : List Edge} {e : Edge} {w after : Cursor} {f : Frame}
    (inv : Invariant installed h e.before w)
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    (parent : e.actor = some pid1) (tag : f.kind = 0x82)
    (fresh : f ∉ planned installed h w) (next : Endpoint installed (h ++ [e]) e.after after)
    (reserved : f ∈ planned installed (h ++ [e]) after)
    (branch : GateCase (siteAt h e.before)) : siteAt h e.before = .reply := by
  apply owner_of_added inv step parent tag fresh _ branch
  intro v effect
  rwa [same_plan effect.endpoint next]

theorem owner_of_reservation {h : List Edge} {e : Edge} {w : Cursor} {f : Frame}
    (inv : Invariant installed h e.before w)
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    (parent : e.actor = some pid1) (tag : f.kind = 0x82)
    (fresh : f ∉ planned installed h w) (parsed : f ∈ framesAt installed (h ++ [e]))
    (branch : GateCase (siteAt h e.before)) : siteAt h e.before = .reply := by
  exact owner_of_added inv step parent tag fresh (fun _ _ => List.mem_append_left _ parsed) branch

end ProvableZdr.Gate.Contracts.Reply
