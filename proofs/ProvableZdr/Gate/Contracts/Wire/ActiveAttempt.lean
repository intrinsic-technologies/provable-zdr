import ProvableZdr.Gate.Contracts.Attempt.Observe

namespace ProvableZdr.Gate.Contracts.Wire
open ProvableZdr.Spec ProvableZdr.Spec.Gate LinuxUser
open ProvableZdr.Gate.Contracts.Attempt

set_option quotPrecheck false
local notation "Modify" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed
local notation "Request" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
local notation "File" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.fileStep

private structure OpenAt (active : Option Nat) (attempts : Array Gate.Attempt) : Prop where
  check : ∀ i q, active = some i → attempts[i]? = some q → q.finishAt = none

private abbrev Unfinished (a : Monitor) := OpenAt a.active a.attempts

private theorem same {a b : Monitor} (h : Unfinished a) (act : b.active = a.active)
    (entries : b.attempts = a.attempts) : Unfinished b :=
  ⟨fun i q active found => h.check i q (act ▸ active) (entries ▸ found)⟩

private theorem idle {a : Monitor} (noneAt : a.active = none) : Unfinished a :=
  ⟨fun _ _ act _ => by rw [noneAt] at act; contradiction⟩

private theorem modified {a : Monitor} {f : Gate.Attempt → Gate.Attempt} (h : Unfinished a)
    (keeps : ∀ q, (f q).finishAt = q.finishAt) : Unfinished (Modify a f) := by
  constructor
  intro i q active found
  rw [modifyAttempt_active] at active
  rw [modifyAttempt_get,if_pos active] at found
  obtain ⟨old,idx,rfl⟩ := Option.map_eq_some_iff.mp found
  exact (keeps _).trans (h.check _ _ active idx)

private theorem fresh {a : Monitor} (base : Array Gate.Attempt) (pos i : Nat)
    (active : a.active = some i) (size : i = base.size)
    (entries : a.attempts = base.push {beginAt := pos}) : Unfinished a := by
  constructor
  intro j q act found
  obtain rfl := Option.some.inj (active.symm.trans act)
  simp [entries,size] at found
  obtain rfl := found
  rfl

private theorem fed {a : Monitor} (h : Unfinished a) (input : Input) : Unfinished (Feed a input) := by
  rw [feed_def]
  simp only [Id.run]
  repeat' split
  all_goals first
    | exact same h rfl rfl
    | exact idle rfl
    | (refine fresh _ _ _ rfl ?_ rfl; simp_all [modifyAttempt_def,Array.size_modify]; done)
    | (exfalso; simp_all [modifyAttempt_def])

private theorem accepted {a : Monitor} (h : Unfinished a) (b : ByteArray) : Unfinished (acceptBytes a b) := by
  unfold acceptBytes
  simp only [Id.run]
  repeat' split
  all_goals first | exact same h rfl rfl | exact modified (same h rfl rfl) (fun _ => rfl)

private theorem requested {a : Monitor} (h : Unfinished a) (q : Gate.Attempt) (e : Edge) (c : Call) (n : Int) :
    Unfinished (Request a q e c n) := by
  rw [requestStep_def]
  generalize requestDeadlines = rd
  dsimp only [Id.run]
  repeat' split
  all_goals first
    | exact same h rfl rfl
    | exact fed h _
    | exact modified h (fun _ => rfl)
    | (apply fed; apply modified h; intro; rfl)
    | (apply fed; change Unfinished (Modify a _); exact modified h (fun _ => rfl))

private theorem filed {a : Monitor} (h : Unfinished a) (e : Edge) (c : Call) (n : Int) :
    Unfinished (File a e c n) := by
  rw [fileStep_def]
  simp only [Id.run]
  repeat' split
  all_goals first | exact same h rfl rfl | (apply fed; exact same h rfl rfl)

private theorem keep_loop {α : Type} (xs : List α) (a : Monitor)
    (f : α → Monitor → Id (ForInStep Monitor))
    (one : ∀ x b, Unfinished b → match f x b with | .done z | .yield z => Unfinished z)
    (old : Unfinished a) : Unfinished (forIn xs a f : Id Monitor) := by
  induction xs generalizing a with
  | nil => exact old
  | cons x xs ih =>
    rw [List.forIn_cons]
    have hold := one x a old
    cases eq : f x a with
    | done z => exact (show Unfinished z by simpa only [eq] using hold)
    | yield z => exact ih z (by simpa only [eq] using hold)

private theorem keep_if (c : Prop) [Decidable c] (a b : Monitor)
    (yes : Unfinished a) (no : Unfinished b) : Unfinished (if c then a else b) := by
  split <;> assumption

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem observed (m : Model) (a : Monitor) (e : Edge) (old : Unfinished a) :
    Unfinished (observe m a e) := by
  unfold observe
  cases pair : m.nsm.observe e with
  | mk reqs replies =>
    dsimp only [Id.run,bind,pure]
    generalize first : (forIn (e.events.filterMap m.vsock.output) a _ : Id Monitor) = b
    have kept : Unfinished b := by
      rw [← first]
      apply keep_loop _ _ _ _ old
      intro op x hx
      cases op <;> try exact hx
      rename_i id bs
      by_cases bad : (x.terminalKill || (e.call.bind e.callFile).bind m.vsock.socketId != some id) = true
      · simpa only [bad,ite_true,Unfinished] using hx
      · by_cases session : ((e.call.bind e.callFile).bind (m.vsock.peer e.before) == some (3,5000)) = true
        · simpa only [bad,ite_false,session,ite_true,Bool.false_eq_true,Unfinished] using accepted hx bs
        · by_cases peer : ((e.call.bind e.callFile).bind (m.vsock.peer e.before) != some (3,9000)) = true <;>
            simpa only [bad,session,peer,ite_true,ite_false,Bool.false_eq_true,Unfinished] using hx
    clear first
    by_cases req : (!reqs.isEmpty) = true
    all_goals first | rw [if_pos req] | rw [if_neg req]
    all_goals generalize second : (forIn replies _ _ : Id Monitor) = c
    all_goals
      have again : Unfinished c := by
        rw [← second]
        apply keep_loop
        · intro raw x hx; exact fed hx _
        · exact kept
      clear second
      repeat' first
        | exact again
        | exact requested again _ _ _ _
        | exact filed again _ _ _
        | (apply fed; exact again)
        | (apply fed; split <;> first | exact again | exact fed again .fatal)
        | apply keep_if
        | split

/-- Closing a REP writes the first finish position of its active attempt. -/
theorem active_attempt_unfinished (m : Model) (tr : Trace) {i q}
    (active : (monitor m tr).active = some i) (found : (monitor m tr).attempts[i]? = some q) : q.finishAt = none := by
  suffices all : ∀ es : List Edge, ∀ a : Monitor, Unfinished a →
      Unfinished (es.foldl (fun a e => {observe m a e with pos := a.pos+1}) a) from
    (all tr.edges {} (idle rfl)).check _ _ active found
  intro es
  induction es with
  | nil => exact fun _ h => h
  | cons e es ih => exact fun a h => ih _ (same (observed m a e h) rfl rfl)

end ProvableZdr.Gate.Contracts.Wire
