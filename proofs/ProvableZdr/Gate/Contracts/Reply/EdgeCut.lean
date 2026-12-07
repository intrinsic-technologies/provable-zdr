import ProvableZdr.Gate.Contracts.CallSetup.Joint

namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate Proof

/-- The invariant immediately after this observed edge, including when the
edge ends the finite trace. -/
theorem after_edge {h last w pre e post} (inv : Invariant installed h last w)
    (split : h = pre ++ e :: post) : ∃ old, Invariant installed (pre ++ [e]) e.after old := by
  cases post with
  | nil =>
    have reach : Reached installed (pre ++ e :: []) last := split ▸ inv.reached
    have eq := CallSetup.last_segment reach
    have state : e.after = last := by cases eq.2; rfl
    exact ⟨_,by simpa [split,state] using inv⟩
  | cons z zs =>
    have part : h = (pre ++ [e]) ++ z :: zs := by simp [split,List.append_assoc]
    obtain ⟨old,cut⟩ := inv.prefix (pre ++ [e]).length z (by simp [part])
    have reach : Reached installed (pre ++ e :: z :: zs) last := split ▸ inv.reached
    obtain ⟨_,path⟩ := CallSetup.last_segment reach
    have state : e.after = z.before := by cases path; rfl
    rw [part,show ((pre ++ [e]) ++ z :: zs).take (pre ++ [e]).length = pre ++ [e] from List.take_left] at cut
    exact ⟨old,state ▸ cut⟩

theorem call_actor {e : Edge} {c : Call} (seen : e.call = some c) : e.actor = some c.tid := by
  cases dec : e.decision <;> try {solve | simp [Edge.call,dec] at seen}
  case reply =>
    cases cur : e.before.external.current with
    | none => simp [Edge.call,dec,cur] at seen
    | some tid =>
      cases pending : e.before.external.pendingSyscall? tid with
      | none => simp [Edge.call,dec,cur,pending] at seen
      | some p => simp [Edge.call,dec,cur,pending] at seen; subst c; simp [Edge.actor,dec,cur]
  case resume tid answers =>
    cases present : e.before.external.task? tid with
    | none => simp [Edge.call,dec,present] at seen
    | some t =>
      cases phase : t.phase <;> simp [Edge.call,dec,present,phase] at seen
      subst c
      simp [Edge.actor,dec]

end ProvableZdr.Gate.Contracts.Reply
