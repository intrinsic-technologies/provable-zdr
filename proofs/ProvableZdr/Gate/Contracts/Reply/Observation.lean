import ProvableZdr.Gate.Contracts.Reply.Prefix
import ProvableZdr.Gate.Contracts.Attempt.Observe

namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate
open ProvableZdr.Gate.Contracts.Attempt (requestStep_def fileStep_def inv_bind_forIn)

set_option quotPrecheck false
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
local notation "FileStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.fileStep

/-- Operations on the attempt archive that the observer can perform on one edge. -/
structure ObserverRule (Q : Monitor → Prop) where
  keep {a b} : Q a → b.attempts = a.attempts → (b.valid = true → a.valid = true) → Q b
  invalid {a} : a.valid = false → Q a
  modifyOther {a} : Q a → ∀ (g : Spec.Gate.Attempt → Spec.Gate.Attempt), (∀ q, (g q).emittedReply = q.emittedReply) →
    Q ((privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt) a g)
  feed {a} : Q a → ∀ input, Q (Feed a input)
  accept {a} : Q a → ∀ bytes, Q (acceptBytes a bytes)

variable {Q : Monitor → Prop}
/-- Record updates in these handlers leave the attempts alone and can only invalidate the monitor. -/
local macro "keep_records " rule:term:max h:term : tactic => `(tactic|
  (refine ObserverRule.keep $rule $h rfl ?_
   intro ok
   dsimp only [pure] at ok
   try simp only [Bool.and_eq_true] at ok
   first | exact ok | exact ok.1 | exact ok.1.1))

local macro "preserve_emitted " rule:term:max h:term : tactic => `(tactic|
  (refine ObserverRule.modifyOther $rule $h _ ?_; intro; rfl))

private theorem terminal (rule : ObserverRule Q) {m : Monitor} (h : Q m) :
    Q {m with terminalKill := true} := rule.keep h rfl id

theorem ObserverRule.fileStep (rule : ObserverRule Q) {a : Monitor} {e c n} (h : Q a) : Q (FileStep a e c n) := by
  rw [fileStep_def]
  dsimp only [Id.run]
  repeat' split
  all_goals first
    | exact h
    | exact rule.invalid rfl
    | exact rule.feed h _
    | (apply rule.feed; keep_records rule h)
    | keep_records rule h

theorem ObserverRule.requestStep (rule : ObserverRule Q) {a : Monitor} {q e c n} (h : Q a) :
    Q (RequestStep a q e c n) := by
  rw [requestStep_def]
  generalize requestDeadlines = deadlines
  dsimp only [Id.run]
  repeat' split
  all_goals first
    | exact h
    | exact rule.invalid rfl
    | preserve_emitted rule h
    | exact rule.feed h _
    | (refine rule.feed ?_ _; preserve_emitted rule h)
    | (refine rule.feed (terminal rule ?_) _; preserve_emitted rule h)

-- Traversing the observer's join points requires a predicate in weak head normal form.
private structure Sound (Q : Monitor → Prop) (a : Monitor) : Prop where
  holds : Q a

/-- The frozen observer accounts for all stream fragments before processing
the syscall result, NSM replies or request transitions on this edge. -/
def packets (model : Model) (a : Monitor) (e : Edge) : Monitor := Id.run do
  let mut a := a
  let c := e.call
  let file := c.bind (e.callFile ·)
  let peer := file.bind (model.vsock.peer e.before)
  for op in e.events.filterMap model.vsock.output do
    if let .stream id bs := op then
      if a.terminalKill || file.bind model.vsock.socketId != some id then a := {a with valid := false}
      else if peer == some (3,5000) then
        a := acceptBytes a bs
      else if peer != some (3,9000) then a := {a with valid := false}
  return a

private theorem sound_bind {P : Monitor → Prop} (v : Id Monitor) (k : Monitor → Id Monitor)
    (hv : P v) (hk : ∀ b, P b → P (k b)) : P (bind v k) := hk _ hv

set_option maxHeartbeats 1000000 in
private theorem observe_sound (rule : ObserverRule Q) {model a e}
    (h : Sound Q (packets model a e)) : Sound Q (observe model a e) := by
  unfold ProvableZdr.Spec.Gate.observe Id.run
  repeat inv_have_step
  refine sound_bind _ _ h ?_
  · intro b hb
    inv_have_step
    split
    inv_have_step
    · intro r b hb
      refine inv_bind_forIn _ _ _ _ hb ?_ ?_
      · intro raw b' hb'
        exact ⟨rule.feed hb'.holds (.nsm raw)⟩
      · intro b hb
        repeat' (first | inv_have_step | inv_ite_step | inv_pure_step | (intro) | (split))
        all_goals first
          | exact hb
          | exact ⟨rule.invalid rfl⟩
          | exact ⟨rule.feed hb.holds _⟩
          | exact ⟨rule.fileStep hb.holds⟩
          | exact ⟨rule.requestStep hb.holds⟩
          | (constructor; keep_records rule hb.holds)
          | (constructor; apply rule.feed; keep_records rule hb.holds)
          | (constructor; apply rule.feed; keep_records rule (rule.feed hb.holds .fatal))
          | apply_assumption
    · intro J hJ
      split
      · repeat inv_have_step
        apply hJ
        constructor
        keep_records rule hb.holds
      · exact hJ _ _ hb

theorem ObserverRule.after_packets (rule : ObserverRule Q) {model a e} (h : Q (packets model a e)) :
    Q (Spec.Gate.observe model a e) := (observe_sound rule ⟨h⟩).holds

theorem ObserverRule.observe (rule : ObserverRule Q) {a : Monitor} (h : Q a) (model : Model) (e : Edge) :
    Q (Spec.Gate.observe model a e) := by
  apply rule.after_packets
  unfold packets Id.run
  repeat inv_have_step
  refine inv_bind_forIn _ _ _ _ h ?_ (fun _ hb => hb)
  intro op b hb
  try simp only []
  repeat' split
  all_goals first | exact hb | exact rule.invalid rfl | exact rule.accept hb _

theorem ObserverRule.fold (rule : ObserverRule Q) {a : Monitor} (h : Q a) (model : Model) (es : List Edge) :
    Q (es.foldl (fun m e => {(Spec.Gate.observe model m e) with pos := m.pos + 1}) a) := by
  induction es generalizing a with
  | nil => exact h
  | cons e es ih => exact ih (rule.keep (rule.observe h model e) rfl id)

private theorem prefixRule : ObserverRule Prefixes where
  keep := Prefixes.keep
  invalid := fun bad ok => by simp [bad] at ok
  modifyOther := Prefixes.modifyOther
  feed := Prefixes.feed
  accept := Prefixes.accept

theorem monitor_prefixes (model : Model) (tr : Trace) : Prefixes (monitor model tr) := by
  apply prefixRule.fold
  intro _ j q find
  change (#[] : Array Spec.Gate.Attempt)[j]? = some q at find
  simp at find

end ProvableZdr.Gate.Contracts.Reply
