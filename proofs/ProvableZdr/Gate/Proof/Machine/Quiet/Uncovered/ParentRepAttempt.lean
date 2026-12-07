import ProvableZdr.Gate.Proof.Sub.ReadParts.ProtocolMonitor
import ProvableZdr.Gate.Proof.Sub.SealSite.ActiveAttempt

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire.ReplyAttempt
open Spec Spec.Gate
open Contracts.Attempt (modifyAttempt_def modifyAttempt_active modifyAttempt_get modifyAttempt_session
  feed_def requestStep_def fileStep_def inv_bind_forIn inv_ite inv_pure inv_have inv_have_jp0 inv_have_jp1)

set_option quotPrecheck false
local notation "ModifyAttempt" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
local notation "FileStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.fileStep

/-- At byte zero the active request has no previously emitted reply fragment. -/
private def Fresh (a : Monitor) : Prop := ∀ j q, a.active = some j →
  a.attempts[j]? = some q → a.sentBytes = 0 → q.emittedReply = none

private structure Tracked (a : Monitor) : Prop where
  index : ReadParts.MonOk a
  fresh : Fresh a

private theorem Tracked.congr {a b : Monitor} (h : Tracked a) (active : b.active = a.active)
    (attempts : b.attempts = a.attempts) (ses : b.session = a.session) (sent : b.sentBytes = a.sentBytes) :
    Tracked b := ⟨h.index.congr active (congrArg Array.size attempts) ses,
      fun j q act get sz => h.fresh j q (active ▸ act) (attempts ▸ get) (sent ▸ sz)⟩

private theorem modify_sent (a : Monitor) (f : Attempt → Attempt) :
    (ModifyAttempt a f).sentBytes = a.sentBytes := by
  rw [modifyAttempt_def]; split <;> rfl

private theorem Tracked.modify {a : Monitor} {f : Attempt → Attempt} (h : Tracked a)
    (keep : ∀ q, (f q).emittedReply = q.emittedReply) : Tracked (ModifyAttempt a f) := by
  refine ⟨h.index.modify, ?_⟩
  intro j q act get bytes
  rw [modifyAttempt_active] at act
  rw [modifyAttempt_get, ite_eq_left act] at get
  rw [modify_sent] at bytes
  obtain ⟨old, found, rfl⟩ := Option.map_eq_some_iff.mp get
  exact (keep old).trans (h.fresh j old act found bytes)

private theorem push_lookup {a : Monitor} {i j q} (index : ¬(i != a.attempts.size) = true)
    (act : some i = some j) (pos : (a.attempts.push {beginAt := a.pos})[j]? = some q) :
    q.emittedReply = none := by
  have eq : i = a.attempts.size := by simpa using index
  subst i; cases act
  simpa using congrArg (fun z => z.map Attempt.emittedReply) pos.symm

private theorem Tracked.feed {a : Monitor} {input : Input} (h : Tracked a) : Tracked (Feed a input) := by
  refine ⟨ReadParts.feed_ok h.index, ?_⟩
  rw [feed_def]
  dsimp only [Id.run]
  repeat' split
  all_goals intro j q act found zero
  all_goals dsimp only [pure] at act found zero
  all_goals first
    | exact push_lookup (a := a) (by assumption) act found
    | exact h.fresh j q act found zero
    | contradiction
    | (have allowed := h.index.allows (by rw [show a.active = some j from act]; rfl)
       have impossible {f n} (ph' : a.session.phase = .sending f n) (no : ¬(f.kind == 130) = true) : False := by
         rw [ph'] at allowed
         exact no (beq_iff_eq.mpr allowed)
       exact (impossible (by assumption) (by assumption)).elim)

private theorem Tracked.accept {a : Monitor} (h : Tracked a) (bs : ByteArray) : Tracked (acceptBytes a bs) := by
  refine ⟨h.index.acceptBytes bs, ?_⟩
  unfold acceptBytes
  dsimp only [Id.run]
  repeat' split
  all_goals first
    | exact h.fresh
    | (intro j q act get zero; exact h.fresh j q act get (Nat.add_eq_zero_iff.mp zero).1)
    | (intro j q act get zero
       simp only [pure,modify_sent] at zero
       obtain sz : bs.size = 0 := (Nat.add_eq_zero_iff.mp zero).2
       have empty : bs.isEmpty = true := by simpa [ByteArray.isEmpty,Array.isEmpty] using sz
       simp_all)

private theorem Tracked.terminal {a : Monitor} (h : Tracked a) : Tracked {a with terminalKill := true} :=
  h.congr rfl rfl rfl rfl

local macro "tracked_leaf " h:ident : tactic => `(tactic| first
  | exact $h
  | exact Tracked.congr $h rfl rfl rfl rfl
  | exact Tracked.modify $h (fun _ => rfl)
  | exact Tracked.feed $h
  | exact Tracked.feed (Tracked.modify $h (fun _ => rfl))
  | exact Tracked.feed (Tracked.feed $h)
  | exact Tracked.feed (Tracked.terminal (Tracked.modify $h (fun _ => rfl)))
  | exact Tracked.congr (Tracked.feed $h) rfl rfl rfl rfl
  | exact Tracked.feed (Tracked.congr $h rfl rfl rfl rfl)
  | exact Tracked.feed (Tracked.congr (Tracked.feed $h) rfl rfl rfl rfl))

set_option maxHeartbeats 2000000 in
private theorem Tracked.requestStep {a : Monitor} {q : Attempt} {e : Edge} {c : Call} {n : Int} (h : Tracked a) :
    Tracked (RequestStep a q e c n) := by
  rw [requestStep_def]
  generalize requestDeadlines = rd
  dsimp only [Id.run]
  repeat' split
  all_goals tracked_leaf h

private theorem Tracked.fileStep {a : Monitor} {e : Edge} {c : Call} {n : Int} (h : Tracked a) : Tracked (FileStep a e c n) := by
  rw [fileStep_def]
  simp only [Id.run]
  repeat' split
  all_goals tracked_leaf h

set_option maxHeartbeats 4000000 in
private theorem Tracked.observe {model : Model} {a : Monitor} {e : Edge} (h : Tracked a) : Tracked (observe model a e) := by
  unfold ProvableZdr.Spec.Gate.observe
  unfold Id.run
  repeat inv_have_step
  refine inv_bind_forIn _ _ _ _ h ?_ ?_
  · intro op b hb
    try simp only []
    repeat' split
    all_goals first
      | exact hb
      | exact Tracked.congr hb rfl rfl rfl rfl
      | exact hb.accept _
  · intro b hb
    inv_have_step
    split
    inv_have_step
    · intro r b hb
      refine inv_bind_forIn _ _ _ _ hb ?_ ?_
      · intro raw b' hb'
        exact Tracked.feed (input := .nsm raw) hb'
      · intro b hb
        repeat' (first
          | inv_have_step
          | inv_ite_step
          | inv_pure_step
          | (intro)
          | (split))
        all_goals first
          | (exact hb.fileStep)
          | (exact hb.requestStep)
          | (tracked_leaf hb)
          | (exact Tracked.feed (Tracked.congr (Tracked.feed hb) rfl rfl rfl rfl))
          | (apply_assumption)
    · intro J hJ
      split
      · repeat inv_have_step
        exact hJ _ _ (Tracked.congr hb rfl rfl rfl rfl)
      · exact hJ _ _ hb

private theorem empty_tracked : Tracked ({} : Monitor) := ⟨ReadParts.monOk_empty, by intro j q act; cases act⟩

private theorem monitor_tracked (model : Model) (tr : Trace) : Tracked (monitor model tr) := by
  unfold monitor
  suffices step : ∀ (es : List Edge) (a : Monitor), Tracked a →
      Tracked (es.foldl (fun a e => {(observe model a e) with pos := a.pos + 1}) a) from
    step _ _ empty_tracked
  intro es
  induction es with
  | nil => intro a h; exact h
  | cons e rest ih => intro a h; exact ih _ (Tracked.congr (h.observe (model := model) (e := e)) rfl rfl rfl rfl)


/-- The first byte of a REP belongs to a live request with no prior output fragment. -/
theorem fresh_reply {model : Model} {tr : Trace} {frame : Frame} {next : Phase}
    (valid : (monitor model tr).valid = true) (phase : (monitor model tr).session.phase = .sending frame next)
    (kind : frame.kind = 0x82) (zero : (monitor model tr).sentBytes = 0) :
    ∃ j q, (monitor model tr).active = some j ∧ (monitor model tr).attempts[j]? = some q ∧
      q.emittedReply = none := by
  have history := Sub.SealSite.monitor_actOk model tr
  obtain ⟨j,act⟩ := Option.isSome_iff_exists.mp (history.active valid (by rw [phase]; exact kind))
  have pos := Array.getElem?_eq_getElem (history.bound j act)
  exact ⟨_,_,act,pos,(monitor_tracked model tr).fresh _ _ act pos zero⟩

end ProvableZdr.Gate.Proof.QuietRest.ParentWire.ReplyAttempt
