import ProvableZdr.Gate.Proof.Sub.SealSite.ReplyFrame

namespace ProvableZdr.Gate.Proof.Sub.PostForkRows.DrainState
open Spec Spec.Gate Contracts.Attempt
open SealSite.ReplyFrame (AttPhase att_of_inv advance_att)

set_option quotPrecheck false
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed
local notation "Modify" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt
local notation "Req" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
local notation "File" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.fileStep

private def Before : Phase → Prop
  | .starting .. | .forking .. | .waitingToKill .. => True
  | _ => False

private def OpenPhase : Phase → Prop
  | .starting .. | .forking .. | .waitingToKill .. | .collecting .. => True
  | _ => False

private def Tracks (p : Phase) (q : Attempt) : Prop :=
  (Before p → q.kill = none) ∧ (OpenPhase p → q.drained = false)

private def Holds (a : Monitor) : Prop :=
  ∀ i q, a.active = some i → a.attempts[i]? = some q → Tracks a.session.phase q

private structure Back (old next : Phase) (input : Input) : Prop where
  before : Before next → Before old
  open_ : OpenPhase next → OpenPhase old
  engine : ∀ status marker output, input = .engine status marker output → OpenPhase next → Before old

private theorem backEarly {old next : Phase} {input} (b : Before old) (o : OpenPhase old) : Back old next input :=
  ⟨fun _ => b, fun _ => o, fun _ _ _ _ _ => b⟩

private theorem backClosed {old next : Phase} {input} (b : ¬Before next) (o : ¬OpenPhase next) : Back old next input :=
  ⟨fun h => (b h).elim, fun h => (o h).elim, fun _ _ _ _ h => (o h).elim⟩

private theorem stepBack {s : Session} {input : Input} (att : AttPhase s.phase)
    (quiet : ∀ f n c, s.phase = .sending f n → input ≠ .sent c) :
    Back s.phase (step s input).phase input := by
  rw [step_eq_advance _ _ (advance_att att quiet).1]
  cases hp : s.phase <;> rw [hp] at att <;> try contradiction
  all_goals first | exact backEarly trivial trivial | skip
  all_goals rw [advance_def, hp]
  all_goals cases hi : input
  all_goals first | exact (quiet _ _ _ hp hi).elim | skip
  all_goals simp only [pause_def,emit_def,sendFrame_def,sealBeforeSleep_def]
  all_goals repeat' split
  all_goals first
    | (apply backClosed <;> simp [hp,Before,OpenPhase] <;> done)
    | (constructor <;> simp_all [Before,OpenPhase] <;> done)

/-- Feeding one input either clears the active attempt, allocates a fresh one,
or retains the old active attempt's row. -/
private theorem feedRows (a : Monitor) (input : Input) :
    let b := Feed a input
    b.active = none ∨
      (b.active = some a.attempts.size ∧ b.attempts = a.attempts.push {beginAt := a.pos}) ∨
      (b.active = a.active ∧ b.attempts = a.attempts) := by
  rw [feed_def]; dsimp only [Id.run]
  repeat' split
  all_goals simp_all [pure]

private theorem feedTracks {a : Monitor} {input : Input}
    (att : ∀ j, a.active = some j → AttPhase a.session.phase)
    (kept : ∀ i q, a.active = some i → a.attempts[i]? = some q →
      Back a.session.phase (step a.session input).phase input → Tracks (step a.session input).phase q) :
    Holds (Feed a input) := by
  intro i q active found
  rw [(Contracts.Reply.feed_eff a input).1]
  rcases feedRows a input with idle | ⟨fresh, push⟩ | ⟨act,rows⟩
  · cases idle.symm.trans active
  · cases Option.some.inj (fresh.symm.trans active)
    rw [push,Array.getElem?_push] at found
    simp at found
    subst q
    exact ⟨fun _ => rfl,fun _ => rfl⟩
  · have old := act.symm.trans active
    rw [rows] at found
    apply kept i q old found
    apply stepBack (att i old)
    intro f next c phase sent
    rcases SealSite.ReplyFrame.feed_att a input with ⟨_,_,fresh,push⟩ | ⟨idle | ⟨_,quiet⟩,_⟩
    · have sizes := congrArg Array.size (rows.symm.trans push)
      simp at sizes
    · cases idle.symm.trans active
    · exact quiet f next c phase sent (by have h := att i old; rwa [phase] at h)

private theorem congrH {a b : Monitor} (h : Holds a) (rs : b.attempts = a.attempts)
    (ac : b.active = a.active) (ph : b.session.phase = a.session.phase) : Holds b := by
  intro i q a' r
  exact ph ▸ h i q (ac.symm.trans a') (rs ▸ r)

private theorem feedH {a : Monitor} {input : Input} (h : Holds a)
    (att : ∀ j, a.active = some j → AttPhase a.session.phase) : Holds (Feed a input) := by
  apply feedTracks att
  intro i q act row back
  have old := h i q act row
  exact ⟨fun b => old.1 (back.before b),fun o => old.2 (back.open_ o)⟩

private theorem fatalH (a : Monitor) : Holds (Feed a .fatal) := by
  intro i q _ _
  rw [(Contracts.Reply.feed_eff a .fatal).1]
  rcases step_fatal_phase a.session with eq | eq | eq <;> rw [eq] <;> exact ⟨False.elim,False.elim⟩

private theorem modifyH {a : Monitor} {i q} {f : Attempt → Attempt} (act : a.active = some i)
    (row : a.attempts[i]? = some q) (yes : Tracks a.session.phase (f q)) : Holds (Modify a f) := by
  intro j t ac rs
  rw [modifyAttempt_active,act] at ac
  cases Option.some.inj ac
  have got := modify_active_eq act row (by rw [modifyAttempt_active,act]; simpa using rs)
  subst t
  rwa [modifyAttempt_session]

private theorem engineH {a : Monitor} {i q status marker output k} (h : Holds a)
    (att : ∀ j, a.active = some j → AttPhase a.session.phase)
    (act : a.active = some i) (row : a.attempts[i]? = some q) (killed : q.kill = some k) :
    Holds (Feed (Modify a (fun t => {t with drained := true})) (.engine status marker output)) := by
  apply feedTracks (by simpa only [modifyAttempt_session,modifyAttempt_active] using att)
  intro j t ac rs back
  rw [modifyAttempt_active,act] at ac
  cases Option.some.inj ac
  have got := modify_active_eq act row (by rw [modifyAttempt_active,act]; simpa using rs)
  subst t
  have old := h _ _ act row
  simp only [modifyAttempt_session] at back ⊢
  exact ⟨fun early => old.1 (back.before early),fun open_ => by
    cases (old.1 (back.engine _ _ _ rfl open_)).symm.trans killed⟩

private theorem modifySame {a : Monitor} {b : Monitor} {f : Attempt → Attempt} (h : Holds a)
    (rs : b.attempts = (Modify a f).attempts) (ac : b.active = a.active) (ph : b.session.phase = a.session.phase)
    (kill : ∀ t, (f t).kill = t.kill) (drain : ∀ t, (f t).drained = t.drained) : Holds b := by
  intro i q live got
  obtain ⟨old,prev,rfl⟩ : ∃ old, a.attempts[i]? = some old ∧ f old = q := by
    rw [rs,modifyAttempt_get,ac.symm.trans live] at got
    simpa using got
  obtain ⟨k,d⟩ := h _ _ (ac.symm.trans live) prev
  exact ⟨fun early => (kill old).trans (k (ph ▸ early)),fun early => (drain old).trans (d (ph ▸ early))⟩

private theorem modH {a : Monitor} (h : Holds a) (f : Attempt → Attempt)
    (kill : ∀ t, (f t).kill = t.kill) (drain : ∀ t, (f t).drained = t.drained) : Holds (Modify a f) :=
  modifySame h rfl (modifyAttempt_active _ _) (congrArg Session.phase (modifyAttempt_session _ _)) kill drain

private theorem modAtt {a : Monitor} (att : ∀ j, a.active = some j → AttPhase a.session.phase)
    (f : Attempt → Attempt) : ∀ j, (Modify a f).active = some j → AttPhase (Modify a f).session.phase := by
  simpa only [modifyAttempt_session,modifyAttempt_active] using att

set_option maxHeartbeats 2000000 in
private theorem requestH {a : Monitor} {q : Attempt} {e : Edge} {c : Call} {n : Int}
    (h : Holds a) (mi : MInv a) {i : Nat} (act : a.active = some i) (row : a.attempts[i]? = some q) :
    Holds (Req a q e c n) := by
  have att := fun j (live : a.active = some j) => att_of_inv mi live
  have old := h i q act row
  rw [requestStep_def]; generalize requestDeadlines = rd; dsimp only [Id.run]
  repeat' split
  all_goals try inv_pure_step
  all_goals first
    | exact h
    | exact congrH h rfl rfl rfl
    | exact fatalH _
    | exact feedH h att
    | exact modH h _ (fun _ => rfl) (fun _ => rfl)
    | exact feedH (modH h _ (fun _ => rfl) (fun _ => rfl)) (modAtt att _)
    | (apply engineH h att act row; assumption)
    | (apply modifyH act row; apply And.intro
       · intro early; rw [‹a.session.phase = .collecting ..›] at early; contradiction
       · exact old.2)
    | skip
  all_goals done

private theorem fileH {a : Monitor} {e : Edge} {c : Call} {n : Int} (h : Holds a) (mi : MInv a) :
    Holds (File a e c n) := by
  have att := fun j (live : a.active = some j) => att_of_inv mi live
  rw [fileStep_def]; simp only [Id.run]; repeat' split
  all_goals first
    | exact h
    | exact congrH h rfl rfl rfl
    | exact feedH h att
    | exact feedH (congrH h rfl rfl rfl) att

private def Both (a : Monitor) : Prop := Holds a ∧ MInv a

private theorem Both.same {a b : Monitor} (h : Both a) (rs : b.attempts = a.attempts)
    (ac : b.active = a.active) (se : b.session = a.session) : Both b :=
  ⟨congrH h.1 rs ac (congrArg Session.phase se),h.2.congr rs ac se⟩

private theorem Both.input {a : Monitor} {input : Input} (h : Both a) (ok : Harmless input) : Both (Feed a input) :=
  ⟨feedH h.1 (fun _ active => att_of_inv h.2 active),h.2.feed_harmless ok⟩

private theorem Both.accept {a : Monitor} (h : Both a) (bs : ByteArray) : Both (acceptBytes a bs) := by
  refine ⟨?_,h.2.acceptBytes bs⟩
  unfold acceptBytes; simp only [Id.run]; repeat' split
  all_goals try inv_pure_step
  all_goals first
    | exact congrH h.1 rfl rfl rfl
    | (apply modH <;> first | exact congrH h.1 rfl rfl rfl | (intro; rfl))

set_option maxHeartbeats 3000000 in
private theorem Both.observe {model : Model} {a : Monitor} {e : Edge} (h : Both a) : Both (observe model a e) := by
  unfold ProvableZdr.Spec.Gate.observe Id.run
  repeat inv_have_step
  refine inv_bind_forIn _ _ _ _ h ?_ ?_
  · intro op b hb
    try simp only []
    repeat' split
    all_goals first | exact hb | exact Both.same hb rfl rfl rfl | exact Both.accept hb _
  · intro b hb
    inv_have_step
    split
    inv_have_step
    · intro r b hb
      refine inv_bind_forIn _ _ _ _ hb ?_ ?_
      · intro raw b' hb'; exact Both.input (input := .nsm raw) hb' trivial
      · intro b hb
        repeat' (first | inv_have_step | inv_ite_step | inv_pure_step | (intro) | (split))
        all_goals first
          | exact hb
          | exact Both.same hb rfl rfl rfl
          | exact Both.input hb trivial
          | exact Both.input (Both.same hb rfl rfl rfl) trivial
          | exact Both.input (Both.same (Both.input (input := .fatal) hb trivial) rfl rfl rfl) trivial
          | exact ⟨fileH hb.1 hb.2,hb.2.fileStep⟩
          | (exact ⟨requestH hb.1 hb.2 ‹_› ‹_›,hb.2.requestStep ‹_› ‹_›⟩)
          | (apply_assumption; done)
    · intro J hJ
      split
      · repeat inv_have_step
        exact hJ _ _ (Both.same hb rfl rfl rfl)
      · exact hJ _ _ hb

/-- The currently collecting attempt has not seen output EOF. EOF needs a recorded kill
and takes the collecting session out of its read phase. -/
theorem collecting {model : Model} {tr : Trace} {i q keys j r}
    (act : (monitor model tr).active = some i) (row : (monitor model tr).attempts[i]? = some q)
    (phase : (monitor model tr).session.phase = .collecting keys j r) : q.drained = false := by
  have fold (es : List Edge) (a : Monitor) (st : Both a) :
      Both (es.foldl (fun a e => {observe model a e with pos := a.pos + 1}) a) := by
    induction es generalizing a with
    | nil => exact st
    | cons e more ih => exact ih _ (Both.same (Both.observe (model := model) (e := e) st) rfl rfl rfl)
  have start : Both {} := by
    refine ⟨?_,empty_inv⟩
    intro i q act _
    cases act
  have proof : Both (monitor model tr) := fold _ _ start
  exact (proof.1 _ _ act row).2 (phase ▸ trivial)

end ProvableZdr.Gate.Proof.Sub.PostForkRows.DrainState
