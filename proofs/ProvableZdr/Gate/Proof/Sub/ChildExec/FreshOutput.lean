import ProvableZdr.Gate.Contracts.Attempt.Observe

namespace ProvableZdr.Gate.Proof.Sub.ChildExec.FreshOutput
open ProvableZdr.Spec ProvableZdr.Spec.Gate LinuxUser
open ProvableZdr.Gate.Contracts.Attempt

set_option quotPrecheck false
local notation "Modify" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed
local notation "Request" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
local notation "File" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.fileStep

private structure AtActive (active : Option Nat) (attempts : Array Gate.Attempt) : Prop where
  check : ∀ i q, active = some i → attempts[i]? = some q → q.waited = none → q.output = .empty ∧ q.drained = false

private abbrev Unread (a : Monitor) := AtActive a.active a.attempts

private theorem same {a b : Monitor} (h : Unread a) (act : b.active = a.active)
    (entries : b.attempts = a.attempts) : Unread b :=
  ⟨fun i q active found => h.check i q (act ▸ active) (entries ▸ found)⟩

private theorem idle {a : Monitor} (noneAt : a.active = none) : Unread a :=
  ⟨fun _ _ act _ => by rw [noneAt] at act; contradiction⟩

private theorem update {a : Monitor} {f : Gate.Attempt → Gate.Attempt}
    (keeps : ∀ i q, a.active = some i → a.attempts[i]? = some q →
      (f q).waited = none → (f q).output = .empty ∧ (f q).drained = false) : Unread (Modify a f) := by
  constructor
  intro i q active found
  rw [modifyAttempt_active] at active
  rw [modifyAttempt_get,if_pos active] at found
  obtain ⟨old,idx,rfl⟩ := Option.map_eq_some_iff.mp found
  exact keeps i old active idx

private theorem modified {a : Monitor} {f : Gate.Attempt → Gate.Attempt} (h : Unread a)
    (keeps : ∀ q, ((f q).waited = none → (f q).output = .empty ∧ (f q).drained = false) =
      (q.waited = none → q.output = .empty ∧ q.drained = false)) : Unread (Modify a f) :=
  update (fun i q act row => (keeps q).symm ▸ h.check i q act row)

private theorem waited {a : Monitor} {i : Nat} {q : Gate.Attempt} {f : Gate.Attempt → Gate.Attempt}
    (act : a.active = some i) (row : a.attempts[i]? = some q)
    (set : (f q).waited ≠ none) : Unread (Modify a f) := by
  apply update
  intro k old active found
  cases Option.some.inj (act.symm.trans active)
  cases Option.some.inj (row.symm.trans found)
  exact fun none_ => (set none_).elim

private theorem fresh {a : Monitor} (base : Array Gate.Attempt) (pos i : Nat)
    (active : a.active = some i) (size : i = base.size)
    (entries : a.attempts = base.push {beginAt := pos}) : Unread a := by
  constructor
  intro j q act found
  obtain rfl := Option.some.inj (active.symm.trans act)
  simp [entries,size] at found
  obtain rfl := found
  exact fun _ => ⟨rfl,rfl⟩

private theorem fed {a : Monitor} (h : Unread a) (input : Input) : Unread (Feed a input) := by
  rw [feed_def]
  simp only [Id.run]
  repeat' split
  all_goals first
    | exact same h rfl rfl
    | exact idle rfl
    | (refine fresh _ _ _ rfl ?_ rfl; simp_all [modifyAttempt_def,Array.size_modify]; done)
    | (exfalso; simp_all [modifyAttempt_def])

private theorem accepted {a : Monitor} (h : Unread a) (b : ByteArray) : Unread (acceptBytes a b) := by
  unfold acceptBytes
  simp only [Id.run]
  repeat' split
  all_goals first | exact same h rfl rfl | exact modified (same h rfl rfl) (fun _ => rfl)

private theorem requested {a : Monitor} (h : Unread a) {i : Nat} (q : Gate.Attempt) (e : Edge) (c : Call) (n : Int)
    (act : a.active = some i) (row : a.attempts[i]? = some q) :
    Unread (Request a q e c n) := by
  rw [requestStep_def]
  generalize requestDeadlines = rd
  dsimp only [Id.run]
  repeat' split
  all_goals first
    | exact same h rfl rfl
    | exact fed h _
    | exact modified h (fun _ => rfl)
    | (apply waited act row; simp_all; done)
    | (apply fed; apply waited act row; simp_all; done)
    | (apply fed; exact modified h (fun _ => rfl))
    | (apply fed; change Unread (Modify a _); exact modified h (fun _ => rfl))

private theorem filed {a : Monitor} (h : Unread a) (e : Edge) (c : Call) (n : Int) :
    Unread (File a e c n) := by
  rw [fileStep_def]
  simp only [Id.run]
  repeat' split
  all_goals first | exact same h rfl rfl | (apply fed; exact same h rfl rfl)

private theorem keep_loop {α : Type} (xs : List α) (a : Monitor)
    (f : α → Monitor → Id (ForInStep Monitor))
    (one : ∀ x b, Unread b → match f x b with | .done z | .yield z => Unread z)
    (old : Unread a) : Unread (forIn xs a f : Id Monitor) := by
  induction xs generalizing a with
  | nil => exact old
  | cons x xs ih =>
    rw [List.forIn_cons]
    have hold := one x a old
    cases eq : f x a with
    | done z => exact (show Unread z by simpa only [eq] using hold)
    | yield z => exact ih z (by simpa only [eq] using hold)

private theorem keep_if (c : Prop) [Decidable c] (a b : Monitor)
    (yes : Unread a) (no : Unread b) : Unread (if c then a else b) := by
  split <;> assumption

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem observed (m : Model) (a : Monitor) (e : Edge) (old : Unread a) :
    Unread (observe m a e) := by
  unfold observe
  cases pair : m.nsm.observe e with
  | mk reqs replies =>
    dsimp only [Id.run,bind,pure]
    generalize first : (forIn (e.events.filterMap m.vsock.output) a _ : Id Monitor) = b
    have kept : Unread b := by
      rw [← first]
      apply keep_loop _ _ _ _ old
      intro op x hx
      cases op <;> try exact hx
      rename_i id bs
      by_cases bad : (x.terminalKill || (e.call.bind e.callFile).bind m.vsock.socketId != some id) = true
      · simpa only [bad,ite_true,Unread] using hx
      · by_cases session : ((e.call.bind e.callFile).bind (m.vsock.peer e.before) == some (3,5000)) = true
        · simpa only [bad,ite_false,session,ite_true,Bool.false_eq_true,Unread] using accepted hx bs
        · by_cases peer : ((e.call.bind e.callFile).bind (m.vsock.peer e.before) != some (3,9000)) = true <;>
            simpa only [bad,session,peer,ite_true,ite_false,Bool.false_eq_true,Unread] using hx
    clear first
    by_cases req : (!reqs.isEmpty) = true
    all_goals first | rw [if_pos req] | rw [if_neg req]
    all_goals generalize second : (forIn replies _ _ : Id Monitor) = c
    all_goals
      have again : Unread c := by
        rw [← second]
        apply keep_loop
        · intro raw x hx; exact fed hx _
        · exact kept
      clear second
      repeat' first
        | exact again
        | (apply requested again <;> assumption)
        | exact filed again _ _ _
        | (apply fed; exact again)
        | (apply fed; split <;> first | exact again | exact fed again .fatal)
        | apply keep_if
        | split

/-- The request monitor accepts output and EOF only after it records the child wait. -/
theorem unwaited_output (m : Model) (tr : Trace) {i q}
    (active : (monitor m tr).active = some i) (found : (monitor m tr).attempts[i]? = some q) : q.waited = none → q.output = .empty ∧ q.drained = false := by
  suffices all : ∀ es : List Edge, ∀ a : Monitor, Unread a →
      Unread (es.foldl (fun a e => {observe m a e with pos := a.pos+1}) a) from
    (all tr.edges {} (idle rfl)).check _ _ active found
  intro es
  induction es with
  | nil => exact fun _ h => h
  | cons e es ih => exact fun a h => ih _ (same (observed m a e h) rfl rfl)

end ProvableZdr.Gate.Proof.Sub.ChildExec.FreshOutput
