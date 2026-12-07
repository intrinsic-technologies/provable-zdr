import ProvableZdr.Gate.Contracts.Wire.Terminal
import ProvableZdr.Gate.Proof.Invariant
import Lean

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof

private def KillPhase (a : Monitor) : Prop := a.terminalKill = true → TerminalPhase a.session.phase

local syntax "obs%" ident : term
local macro_rules
  | `(obs% $n:ident) => pure (Lean.mkIdent (Lean.mkPrivateNameCore
      `ProvableZdr.Spec.Gate.Observation (`ProvableZdr.Spec.Gate ++ n.getId)))
local syntax "expand_obs " ident : tactic
local macro_rules
  | `(tactic| expand_obs $n:ident) =>
    `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore `ProvableZdr.Spec.Gate.Observation (`ProvableZdr.Spec.Gate ++ n.getId))))

private theorem modified (a : Monitor) (f : Attempt → Attempt) :
    ((obs% modifyAttempt) a f).terminalKill = a.terminalKill ∧
      ((obs% modifyAttempt) a f).session = a.session := by
  expand_obs modifyAttempt
  split <;> exact ⟨rfl,rfl⟩

private theorem fed (a : Monitor) (i : Input) :
    ((obs% feed) a i).terminalKill = a.terminalKill ∧ ((obs% feed) a i).session = step a.session i := by
  constructor <;> expand_obs feed <;> dsimp only [Id.run,pure,bind]
  all_goals repeat' first | rfl | rw [(modified ..).1] | rw [(modified ..).2] | split

private theorem keep_modify {a : Monitor} (f : Attempt → Attempt) (h : KillPhase a) :
    KillPhase ((obs% modifyAttempt) a f) := by
  simpa only [KillPhase,(modified ..).1,(modified ..).2] using h

private theorem keep_feed {a : Monitor} (i : Input) (h : KillPhase a) : KillPhase ((obs% feed) a i) := by
  simp only [KillPhase,(fed ..).1,(fed ..).2]
  intro killed
  exact (terminal_step a.session (h killed) i).1

private theorem fatal_feed (a : Monitor) : KillPhase ((obs% feed) a .fatal) := by
  simp only [KillPhase,(fed ..).1,(fed ..).2]
  intro _
  rcases a with ⟨s,_,_,_,_,_,_,_,_,_⟩
  rcases s with ⟨life,ph,buf,actions⟩
  cases ph <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)

private theorem keep_accept (a : Monitor) (bs) (old : KillPhase a) : KillPhase (acceptBytes a bs) := by
  unfold acceptBytes
  dsimp only [Id.run,pure,bind]
  repeat' first | exact old | exact keep_modify _ old | split

local macro "kill_cases" : tactic => `(tactic|
  (dsimp only [Id.run,pure,bind]
   repeat' first | assumption | exact fatal_feed _ | (apply keep_feed; assumption) | (apply keep_modify; assumption) | (apply keep_feed; apply keep_modify; assumption) | split))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private theorem keep_request (a : Monitor) (q e c n) (old : KillPhase a) :
    KillPhase ((obs% requestStep) a q e c n) := by
  expand_obs requestStep
  kill_cases

private theorem keep_file (a : Monitor) (e c n) (old : KillPhase a) :
    KillPhase ((obs% fileStep) a e c n) := by
  expand_obs fileStep
  kill_cases

private theorem keep_loop {α : Type} (xs : List α) (a : Monitor)
    (f : α → Monitor → Id (ForInStep Monitor))
    (one : ∀ x b, KillPhase b → match f x b with | .done z | .yield z => KillPhase z)
    (old : KillPhase a) : KillPhase (forIn xs a f : Id Monitor) := by
  induction xs generalizing a with
  | nil => exact old
  | cons x xs ih =>
    rw [List.forIn_cons]
    have hold := one x a old
    cases eq : f x a with
    | done z => exact (show KillPhase z by simpa only [eq] using hold)
    | yield z => exact ih z (by simpa only [eq] using hold)

private theorem keep_if (c : Prop) [Decidable c] (a b : Monitor)
    (yes : KillPhase a) (no : KillPhase b) : KillPhase (if c then a else b) := by
  split <;> assumption

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem keep_observe (m : Model) (a : Monitor) (e : Edge) (old : KillPhase a) :
    KillPhase (observe m a e) := by
  unfold observe
  cases pair : m.nsm.observe e with
  | mk reqs replies =>
    dsimp only [Id.run,bind,pure]
    generalize first : (forIn (e.events.filterMap m.vsock.output) a _ : Id Monitor) = b
    have kept : KillPhase b := by
      rw [← first]
      apply keep_loop _ _ _ _ old
      intro op x hx
      cases op <;> try exact hx
      rename_i id bs
      by_cases bad : (x.terminalKill || (e.call.bind e.callFile).bind m.vsock.socketId != some id) = true
      · simpa only [bad,ite_true,KillPhase] using hx
      · by_cases session : ((e.call.bind e.callFile).bind (m.vsock.peer e.before) == some (3,5000)) = true
        · simpa only [bad,ite_false,session,ite_true,Bool.false_eq_true,KillPhase] using keep_accept x bs hx
        · by_cases peer : ((e.call.bind e.callFile).bind (m.vsock.peer e.before) != some (3,9000)) = true <;>
            simpa only [bad,session,peer,ite_true,ite_false,Bool.false_eq_true,KillPhase] using hx
    clear first
    by_cases req : (!reqs.isEmpty) = true
    all_goals first | rw [if_pos req] | rw [if_neg req]
    all_goals generalize second : (forIn replies _ _ : Id Monitor) = c
    all_goals
      have again : KillPhase c := by
        rw [← second]
        apply keep_loop
        · intro raw x hx; exact keep_feed _ hx
        · exact kept
      clear second
      repeat' first | exact again | exact keep_request _ _ _ _ _ again | exact keep_file _ _ _ _ again | exact keep_feed _ again | exact fatal_feed _ | (apply keep_feed; exact fatal_feed _) | (apply keep_feed; split <;> first | exact again | exact fatal_feed _) | apply keep_if | split

/-- A READY or other sending phase rules out a previous terminal cleanup kill,
for any observed prefix. -/
theorem sending_no_terminal_kill (m : Model) (h : List Edge) {f next}
    (phase : (monAt m h).session.phase = .sending f next) : (monAt m h).terminalKill = false := by
  have fold (xs : List Edge) (a : Monitor) (initial : KillPhase a) :
      KillPhase (xs.foldl (fun a e => {(observe m a e) with pos := a.pos + 1}) a) := by
    induction xs generalizing a with
    | nil => exact initial
    | cons e xs ih => exact ih _ (keep_observe m a e initial)
  have held : KillPhase (monAt m h) := fold h {} (by intro bad; contradiction)
  cases killed : (monAt m h).terminalKill with
  | false => rfl
  | true =>
    have terminal := held killed
    rw [phase] at terminal
    rcases terminal with bad | bad | bad <;> contradiction

end ProvableZdr.Gate.Contracts.Wire
