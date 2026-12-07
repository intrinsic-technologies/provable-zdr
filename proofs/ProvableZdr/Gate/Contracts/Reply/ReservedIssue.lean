import ProvableZdr.Gate.Contracts.Reply.Reservation
import ProvableZdr.Gate.Contracts.Reply.IssuedWrite

namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate Proof CallSetup LinuxUser

/-- A saved syscall retains the issuing release site along every proper
prefix of its blocked interval, even at a peer network decision. -/
private theorem EntryInterval.sites {h entry pre issue delay} (span : EntryInterval h entry pre issue delay)
    (a : List Edge) (e : Edge) (b : List Edge) (split : issue :: delay = a ++ e :: b) :
    siteAt (pre ++ a) e.before = siteAt pre issue.before := by
  cases a with
  | nil => cases (List.cons.inj split).1; simp
  | cons head a =>
    obtain ⟨rfl,part⟩ := List.cons.inj split
    have sub : EntryInterval (pre ++ issue :: a) entry pre issue a := by
      refine ⟨rfl,span.step,span.before,span.after,?_⟩
      intro z mem
      exact span.continuous z (part ▸ List.mem_append_left _ mem)
    exact sub.site_while_saved (span.continuous e (by simp [part])).1

/-- If the held syscall is a non-writer, its credit retries cannot account
for the first reservation. The same incomplete REP then preceded the issue
itself. This applies also when the observed last packet is the first reply. -/
theorem reserved_before_issue {h s w entry pre issue delay f} (inv : Invariant installed h s w)
    (span : EntryInterval h entry pre issue delay) (reserve : NewPlanWriter f)
    (notWriter : ¬ (siteAt pre issue.before).writes)
    (held : w.tail = some f) (absent : f ∉ framesAt installed h) :
    ∃ v, Invariant installed pre issue.before v ∧ v.tail = some f := by
  obtain ⟨v,archive⟩ := inv.prefix pre.length issue (by simp [span.split])
  have start : Invariant installed pre issue.before v := by simpa [span.split] using archive
  have whole : Invariant installed (pre ++ issue :: delay) s w := span.split ▸ inv
  obtain ⟨step,rest⟩ := last_segment whole.reached
  have path : DispatcherPath issue.before (issue :: delay) s := .cons step (fun _ => trivial) rest
  have member : f ∈ planned installed h w := List.mem_append_right _ (by simp [held])
  have prior := planned_before_segment reserve path whole start
    (fun a e b split => (span.sites a e b split) ▸ notWriter) (span.split ▸ member)
  have earlier : f ∉ framesAt installed pre := fun seen => absent
    ((frames_of_prefix (m := installed) (show pre <+: h from ⟨_,span.split.symm⟩)).sublist.subset seen)
  have tail := (List.mem_append.mp prior).resolve_left earlier
  refine ⟨v,start,?_⟩
  cases atTail : v.tail with
  | none => simp [atTail] at tail
  | some g => obtain rfl := List.mem_singleton.mp (by simpa only [atTail,Option.toList_some] using tail : f ∈ [g]); rfl

end ProvableZdr.Gate.Contracts.Reply
