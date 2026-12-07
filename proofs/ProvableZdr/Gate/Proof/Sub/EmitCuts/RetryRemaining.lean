import ProvableZdr.Gate.Proof.Sub.EmitCuts.RetryNumber
import ProvableZdr.Gate.Contracts.Launch.DeadlinesMonitor

namespace ProvableZdr.Gate.Proof.Sub.EmitCuts.RetryRemaining
open Spec Spec.Gate LinuxUser

open Lean in
local macro "obs%" n:ident : term =>
  pure (mkIdent (mkPrivateNameCore `ProvableZdr.Spec.Gate.Observation (`ProvableZdr.Spec.Gate ++ n.getId)))

open Lean in
local macro "stage%" n:ident : term =>
  pure (mkIdent (mkPrivateNameCore `ProvableZdr.Gate.Contracts.Launch.DeadlinesMonitor
    (`ProvableZdr.Gate.Proof.Launch ++ n.getId)))

open Lean in
local macro "unfoldObs " n:ident : tactic => do
  let name := mkIdent (mkPrivateNameCore `ProvableZdr.Spec.Gate.Observation (`ProvableZdr.Spec.Gate ++ n.getId))
  `(tactic| unfold $name)

open Lean in
local macro "unfoldStage " n:ident : tactic => do
  let name := mkIdent (mkPrivateNameCore `ProvableZdr.Gate.Contracts.Launch.DeadlinesMonitor
    (`ProvableZdr.Gate.Proof.Launch ++ n.getId))
  `(tactic| unfold $name)

private theorem modify (a : Monitor) (f : Attempt → Attempt) :
    ((obs% modifyAttempt) a f).retryRemaining = a.retryRemaining := by
  unfoldObs modifyAttempt
  split <;> rfl

private theorem feed (a : Monitor) (input : Input) :
    ((obs% feed) a input).retryRemaining = a.retryRemaining := by
  unfoldObs feed
  dsimp only [Id.run,pure,bind]
  repeat' first | rfl | rw [modify] | split

private theorem bytes (a : Monitor) (bs : ByteArray) : (acceptBytes a bs).retryRemaining = a.retryRemaining := by
  unfold acceptBytes
  dsimp only [Id.run,pure,bind]
  repeat' first | rfl | rw [modify] | split

set_option maxHeartbeats 1600000 in
private theorem request (a : Monitor) (q e c n) :
    ((obs% requestStep) a q e c n).retryRemaining = a.retryRemaining := by
  unfoldObs requestStep
  dsimp only [Id.run,pure,bind]
  generalize requestDeadlines = deadlines
  repeat' split
  all_goals simp only [feed, modify]

private theorem file (a : Monitor) (e c n) :
    ((obs% fileStep) a e c n).retryRemaining = a.retryRemaining := by
  unfoldObs fileStep
  dsimp only [Id.run,pure,bind]
  repeat' first | rfl | rw [feed] | split

private theorem tail (e c a n) : ((stage% obsTail) e c a n).retryRemaining = a.retryRemaining := by
  unfoldStage obsTail
  dsimp only [Id.run,pure,bind]
  repeat' first | rfl | rw [feed] | rw [request] | rw [file] | split

private theorem peer (m e c a n) : ((stage% obsPeer) m e c a n).retryRemaining = a.retryRemaining := by
  unfoldStage obsPeer
  dsimp only [Id.run,pure,bind]
  repeat' first | rfl | rw [feed] | rw [tail] | split

private theorem pause (m e c a n) : ((stage% obs34) m e c a n).retryRemaining = a.retryRemaining := by
  unfoldStage obs34
  dsimp only [Id.run,pure,bind]
  repeat' first | rfl | rw [peer] | split

private theorem result (m : Model) (e : Edge) (c : Call) (a : Monitor) (one : a.retryRemaining = 1000000000)
    (noIntr : c.nr = 230 → c.result ≠ some (-4)) : ((stage% obsRes) m e c a).retryRemaining = 1000000000 := by
  unfoldStage obsRes
  dsimp only [Id.run,pure,bind]
  repeat' first | exact one | rfl | rw [feed] | rw [pause] | split
  all_goals exfalso; apply noIntr (by simpa using ‹(c.nr == 230) = true›)
  all_goals rename_i n _; first | assumption | simp_all

private theorem body (m : Model) (e : Edge) (c : Call) (a : Monitor) (one : a.retryRemaining = 1000000000)
    (noIntr : c.tid = pid1 → c.nr = 230 → c.result ≠ some (-4)) :
    ((stage% obsBody) m e c a).retryRemaining = 1000000000 := by
  have guard34 (who : c.tid = pid1) : ((stage% obsGuard34) m e c a).retryRemaining = 1000000000 := by
    unfoldStage obsGuard34
    dsimp only [Id.run,pure,bind]
    repeat' first | exact one | exact result m e c a one (noIntr who) | split
  unfoldStage obsBody
  dsimp only [Id.run,pure,bind]
  repeat' first | exact one | (apply guard34; simp_all) | split

private def YieldOne : ForInStep Monitor → Prop
  | .done b | .yield b => b.retryRemaining = 1000000000

private theorem conditional (p : Prop) [Decidable p] (x y : ForInStep Monitor)
    (yes : YieldOne x) (no : YieldOne y) : YieldOne (if p then x else y) := by
  split <;> assumption

private theorem forIn_one {α : Type} (xs : List α) (a : Monitor)
    (f : α → Monitor → Id (ForInStep Monitor)) (one : a.retryRemaining = 1000000000)
    (keep : ∀ x cur, cur.retryRemaining = 1000000000 → YieldOne (f x cur)) :
    (forIn xs a f).retryRemaining = 1000000000 := by
  induction xs generalizing a with
  | nil => exact one
  | cons x xs ih =>
    rw [List.forIn_cons]
    have next := keep x a one
    cases tag : f x a with
    | done b => rw [tag] at next; exact next
    | yield b => rw [tag] at next; exact ih _ next

/-- The observer updates the retry interval only on an interrupted relative
sleep. All stream, NSM, request and file observations preserve the interval or
reset it to one second. -/
theorem observe_one (m : Model) (e : Edge) (a : Monitor) (one : a.retryRemaining = 1000000000)
    (noIntr : ∀ c, e.call = some c → c.tid = pid1 → c.nr = 230 → c.result ≠ some (-4)) :
    (observe m a e).retryRemaining = 1000000000 := by
  rw [stage% observe_eq_stages]
  dsimp only
  generalize hout : forIn (m := Id) (e.events.filterMap m.vsock.output) a _ = b
  have hb : b.retryRemaining = 1000000000 := by
    rw [←hout]
    apply forIn_one _ _ _ one
    intro ev cur curOne
    cases ev <;> dsimp only [pure]
    all_goals repeat' first | with_reducible apply conditional | exact curOne | exact (bytes _ _).trans curOne
  generalize hnsm : forIn (m := Id) (m.nsm.observe e).2 _ _ = next
  have hnext : next.retryRemaining = 1000000000 := by
    rw [←hnsm]
    apply forIn_one
    · split <;> exact hb
    · intro raw cur current
      dsimp only [pure,YieldOne]
      exact (feed _ _).trans current
  cases call : e.call with
  | none => exact hnext
  | some c => exact body _ _ _ _ hnext (noIntr _ call)

/-- The duration is a monitor history field. Each accepted sleep in the
archive excludes EINTR, the sole observation that could install another
duration. This induction uses only the saved facts at each edge's source. -/
theorem history_one {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    (monAt installed h).retryRemaining = 1000000000 := by
  have advance {g t} (reached : Reached installed g t) : ∀ {v},
      Invariant installed g t v → SourceFacts g t → (monAt installed g).retryRemaining = 1000000000 := by
    induction reached with
    | boot => intro _ _ _; rfl
    | @snoc pre from_ dec to_ ev _ step ih =>
      intro v current facts
      let edge := Edge.mk from_ dec to_ ev
      obtain ⟨w0,archived⟩ := current.prefix pre.length edge (by simp [edge])
      have old : Invariant installed pre from_ w0 := by simpa only [List.take_left] using archived
      have previous : SourceFacts pre from_ := Kept.src_prefix (e := edge) (tail := []) facts rfl
      have one := observe_one installed edge (monAt installed pre) (ih old previous)
        (fun _ call who nr => CleanupReturn.sleep_not_interrupted_of_stop old previous.machine previous.extra.stop step call who nr)
      simpa only [monAt, monitor,List.foldl_append,List.foldl_cons,List.foldl_nil] using one
  exact advance inv.reached inv src

theorem retryRemaining : Cleanup.C1.RetryRemaining := by
  intro h s w d u es c inv _ _ _ _ _ _ _ _
  exact history_one inv inv.sourceFacts

end ProvableZdr.Gate.Proof.Sub.EmitCuts.RetryRemaining
