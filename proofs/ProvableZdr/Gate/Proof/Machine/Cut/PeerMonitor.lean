import ProvableZdr.Gate.Contracts.Receive.LoadMonitor
import ProvableZdr.Gate.Proof.Invariant

/-! An edge whose call (if any) is not PID 1's keeps the monitor session: NSM replies are only
read from a PID-1 ioctl reply, transport bytes only update `sentBytes`/`valid`, and a peer's
call only updates `valid`. -/

namespace ProvableZdr.Gate.Proof.Cut
open Spec Spec.Gate LinuxUser

theorem nsm_replies_peer {e : Edge} (peer : ∀ c, e.call = some c → c.tid ≠ pid1) :
    (installed.nsm.observe e).2 = [] := by
  simp only [installed, nsmAPI, Option.get_some]
  cases hd : e.decision <;>
    simp [guard, failure, Alternative.failure, bind, Option.bind]
  all_goals (try split) <;> (try rfl)
  all_goals
    cases call : e.call with
    | none => simp [call]
    | some c =>
      have ne := peer c call
      simp [ne]

/-- The session of `b` is the session of `a`. -/
def SameSession (a b : Monitor) : Prop := b.session = a.session

open Contracts.Attempt Receive in
set_option maxHeartbeats 4000000 in
theorem observe_peer_session {a : Monitor} {e : Edge}
    (peer : ∀ c, e.call = some c → c.tid ≠ pid1) :
    (observe installed a e).session = a.session := by
  have ns := nsm_replies_peer peer
  have split : installed.nsm.observe e = ((installed.nsm.observe e).1, []) := by
    rw [← ns]
  change SameSession a (observe installed a e)
  unfold ProvableZdr.Spec.Gate.observe
  rw [split]
  unfold Id.run
  repeat inv_have_step
  refine bind_forIn2 (P := SameSession a) _ _ _ _ rfl ?_ ?_
  · intro op b hb
    try simp only []
    repeat' split
    all_goals first
      | exact hb
      | exact (acceptBytes_session _ _).trans hb
  · intro b hb
    dsimp only
    simp only [List.forIn_nil]
    repeat' (first
      | inv_have_step
      | inv_ite_step
      | inv_pure_step
      | (rw [pure_bind])
      | (intro)
      | (split))
    all_goals first
      | exact hb
      | (simp only [SameSession] at hb ⊢; exact hb)
      | (exfalso; apply peer _ ‹e.call = some _›; simpa using ‹¬(_ != pid1) = true›)

theorem rxAt_peer_fields {h : List Edge} {e : Edge} (peer : ∀ c, e.call = some c → c.tid ≠ pid1) :
    (rxAt installed (h ++ [e])).frames = (rxAt installed h).frames ∧
    (rxAt installed (h ++ [e])).draws = (rxAt installed h).draws ∧
    (rxAt installed (h ++ [e])).nsm = (rxAt installed h).nsm := by
  have ns := nsm_replies_peer peer
  unfold rxAt received history
  cases call : e.call with
  | none => simp [List.filterMap_append, List.flatMap_append, call, ns]
  | some c =>
    have ne := peer c call
    simp [List.filterMap_append, List.flatMap_append, call, ns, ne, guard, failure,
      Alternative.failure, bind, Option.bind]

theorem rxAt_peer {h : List Edge} {e : Edge} (peer : ∀ c, e.call = some c → c.tid ≠ pid1) :
    ∃ out «ends», rxAt installed (h ++ [e]) = {rxAt installed h with stdout := out, endings := «ends»} := by
  obtain ⟨f, d, n⟩ := rxAt_peer_fields (h := h) peer
  refine ⟨(rxAt installed (h ++ [e])).stdout, (rxAt installed (h ++ [e])).endings, ?_⟩
  generalize rxAt installed (h ++ [e]) = x at f d n ⊢
  cases x
  simp_all

theorem loadKeys_peer {h : List Edge} {e : Edge} (peer : ∀ c, e.call = some c → c.tid ≠ pid1) :
    loadKeys (rxAt installed (h ++ [e])) = loadKeys (rxAt installed h) := by
  obtain ⟨out, «ends», eq⟩ := rxAt_peer (h := h) peer
  rw [eq]; rfl

theorem sk_peer {h : List Edge} {e : Edge} (peer : ∀ c, e.call = some c → c.tid ≠ pid1) :
    sk (rxAt installed (h ++ [e])) = sk (rxAt installed h) := by
  obtain ⟨out, «ends», eq⟩ := rxAt_peer (h := h) peer
  rw [eq]; rfl

theorem hasKeys_peer {h : List Edge} {e : Edge} (peer : ∀ c, e.call = some c → c.tid ≠ pid1) {k : Keys} :
    HasKeys (rxAt installed (h ++ [e])) k ↔ HasKeys (rxAt installed h) k := by
  unfold HasKeys
  rw [loadKeys_peer peer]

end ProvableZdr.Gate.Proof.Cut
