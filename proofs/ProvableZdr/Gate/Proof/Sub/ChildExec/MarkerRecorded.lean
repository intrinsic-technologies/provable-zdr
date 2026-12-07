import ProvableZdr.Gate.Contracts.Reply.MonitorWindow
import ProvableZdr.Gate.Proof.Sub.SealSite.ReplyFrame

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser Contracts.Attempt Contracts.Reply

set_option quotPrecheck false
local notation "ModifyAttempt" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
local notation "FileStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.fileStep

private structure Marked (i : Nat) (a : Monitor) : Prop where
  row : ∃ q, a.attempts[i]? = some q ∧ q.marker.isSome = true

private theorem Marked.keep {i a b} (h : Marked i a) (eq : b.attempts = a.attempts) : Marked i b := by
  constructor
  rw [eq]
  exact h.row

private theorem Marked.modify {i a} (h : Marked i a) (f : Attempt → Attempt)
    (kept : ∀ q, q.marker.isSome = true → (f q).marker.isSome = true) : Marked i (ModifyAttempt a f) := by
  obtain ⟨q,hit,mark⟩ := h.row
  constructor
  rw [modifyAttempt_get]
  split
  · exact ⟨f q, by simp [hit], kept q mark⟩
  · exact ⟨q,hit,mark⟩

private theorem Marked.push {i a b} (h : Marked i a) {q : Attempt} (eq : b.attempts = a.attempts.push q) :
    Marked i b := by
  obtain ⟨old,row,marked⟩ := h.row
  constructor
  refine ⟨old,?_,marked⟩
  have lt := (Array.getElem?_eq_some_iff.mp row).1
  simp [eq,Array.getElem?_push,Nat.ne_of_lt lt,row]

private theorem Marked.same {i a b} (h : Marked i a) (rel : Rel a b)
    (kept : ∀ q', b.attempts[i]? = some q' → ∃ q, a.attempts[i]? = some q ∧ q'.marker = q.marker) :
    Marked i b := by
  obtain ⟨old,was,marked⟩ := h.row
  obtain ⟨q',row,_,_⟩ := rel.2.2.1 i old was
  obtain ⟨q,slot,marker⟩ := kept q' row
  cases Option.some.inj (was.symm.trans slot)
  exact ⟨q',row,marker ▸ marked⟩

private theorem Marked.feed {i a} (h : Marked i a) (input : Input) : Marked i (Feed a input) := by
  rcases SealSite.ReplyFrame.feed_att a input with ⟨_,_,_,push⟩ | ⟨_,kept⟩
  · exact h.push push
  · exact h.same (rel_feed a input) fun q' row =>
      (kept i q' row).imp fun _ x => ⟨x.1,x.2.1.marker⟩

private theorem Marked.accept {i a} (h : Marked i a) (bs : ByteArray) : Marked i (acceptBytes a bs) := by
  exact h.same (acceptBytes_rel a bs) fun q' row =>
    ((SealSite.ReplyFrame.accept_shape a bs).2.2 i q' row).imp fun _ x => ⟨x.1,x.2.marker⟩

private theorem Marked.terminal {i} {a : Monitor} (h : Marked i a) : Marked i {a with terminalKill := true} := h.keep rfl

private theorem Marked.request {i a q e c n} (h : Marked i a) : Marked i (RequestStep a q e c n) := by
  rw [requestStep_def]
  generalize requestDeadlines = rd
  dsimp only [Id.run]
  repeat' split
  all_goals try dsimp only [pure]
  all_goals first
    | exact h.keep rfl
    | exact h.feed _
    | exact h.modify _ (fun _ mark => mark)
    | exact h.modify _ (fun _ _ => rfl)
    | (apply Marked.feed; exact h.modify _ (fun _ mark => mark))
    | (apply Marked.feed; apply Marked.terminal; exact h.modify _ (fun _ mark => mark))

private theorem Marked.file {i a e c n} (h : Marked i a) : Marked i (FileStep a e c n) := by
  rw [fileStep_def]
  dsimp only [Id.run]
  repeat' split
  all_goals first | exact h.keep rfl | (apply Marked.feed; exact h.keep rfl)

set_option maxHeartbeats 4000000 in
private theorem Marked.observe {i a} (h : Marked i a) (e : Edge) : Marked i (observe installed a e) := by
  unfold Spec.Gate.observe Id.run
  repeat inv_have_step
  refine gen_bind_forIn (Q := Marked i) _ _ _ _ h ?_ ?_
  · intro op b hb
    try simp only []
    repeat' split
    all_goals first | exact hb.keep rfl | exact hb.accept _
  · intro b hb
    inv_have_step
    split
    gen_jp_step (Marked i)
    · intro x b hb
      refine gen_bind_forIn (Q := Marked i) _ _ _ _ hb ?_ ?_
      · intro raw b' hb'
        exact hb'.feed (.nsm raw)
      · intro b hb
        repeat' (first | gen_jp_step (Marked i) | inv_have_step | inv_ite_step | inv_pure_step | (intro) | (split))
        all_goals first
          | exact hb.keep rfl
          | exact hb.feed _
          | exact hb.file
          | exact hb.request
          | (apply Marked.feed; exact hb.keep rfl)
          | (apply Marked.feed; exact (hb.feed .fatal).keep rfl)
          | (apply_assumption; done)
    · intro J hJ
      split
      · repeat inv_have_step
        exact hJ _ _ (hb.keep rfl)
      · exact hJ _ _ hb

/-- Once a status read has populated this slot, its marker remains present at every later cut. -/
theorem marker_persists (h : List Edge) {i n r : Nat} (order : n ≤ r) {q q' : Attempt}
    (before : (monAt installed (h.take n)).attempts[i]? = some q)
    (after : (monAt installed (h.take r)).attempts[i]? = some q') (mark : q.marker.isSome = true) :
    q'.marker.isSome = true := by
  have extend (k : Nat) : Marked i (monAt installed (h.take (n+k))) := by
    induction k with
    | zero => exact ⟨q,before,mark⟩
    | succ k ih =>
      rw [← Nat.add_assoc]
      cases he : h[n+k]? with
      | none => simpa [List.take_add_one,he] using ih
      | some e =>
        rw [take_succ_of he]
        exact (ih.observe e).keep (cutMon_snoc _ _).1
  have carry := extend (r-n)
  rw [show n+(r-n) = r by omega] at carry
  obtain ⟨q0,row,marked⟩ := carry.row
  cases Option.some.inj (row.symm.trans after)
  exact marked

end ProvableZdr.Gate.Proof.Sub.ChildExec
