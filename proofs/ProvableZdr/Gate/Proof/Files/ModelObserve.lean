import ProvableZdr.Gate.Proof.Files.ModelFileStep

/-! # Two PID 1 calls the monitor never lets pass

A truncating open that returned ends the session. A write to inode 7 that returned reaches
the file handler while a chunk is being written. -/

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUserPrelude
open ProvableZdr.Gate.Contracts.Attempt (feed_def fileStep_def requestStep_def inv_forIn step_fatal_phase)
open ProvableZdr.Gate.Contracts.Reply (Cls cls Pushed feed_eff acceptBytes_keep)

set_option quotPrecheck false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
local notation "FileStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.fileStep

theorem feed_done (b : Monitor) (input : Input) (generic : input ≠ .fileResult true)
    (done : stage b.session = .done) : stage (Feed b input).session = .done := by
  rw [(feed_eff b input).1]
  rcases step_gen b.session input generic with d | ⟨same, _⟩ | ⟨j, plain, from_, _⟩
  · exact d
  · exact same.trans done
  · rw [done] at from_; cases from_

theorem fatal_done (b : Monitor) : stage (Feed b .fatal).session = .done := by
  rw [(feed_eff b .fatal).1]
  rcases step_fatal_phase b.session with h | h | h <;> simp [stage, cls, Stage.of, h]

/-- Process the socket output and the NSM replies of the edge. -/
local macro "observe_loops " model:ident a:ident e:ident next:ident current:ident : tactic =>
  `(tactic| (
      unfold observe
      dsimp only [Id.run, pure, bind]
      generalize output : forIn (m := Id) (($e).events.filterMap ($model).vsock.output) $a _ = b
      have prior : Gen $a b := by
        rw [← output]
        refine inv_forIn _ _ _ (Gen.refl _) ?_
        intro op m hm
        try simp only []
        repeat' split
        all_goals first
          | exact hm
          | exact Gen.invalid rfl
          | exact hm.eff (Eff.keep (acceptBytes_keep m _).1 (acceptBytes_keep m _).2
              (accept_fileBytes _ _) (accept_valid _ _))
      clear output
      let reqs := (($model).nsm.observe $e).1
      let replies := (($model).nsm.observe $e).2
      by_cases queries : (!reqs.isEmpty) = true
      all_goals first | rw [ite_eq_left queries] | rw [ite_eq_right queries]
      all_goals
        generalize nsm : forIn (m := Id) replies _ _ = $next
        have $current : Gen $a $next := by
          rw [← nsm]
          refine inv_forIn _ _ _ ?_ (fun raw m hm =>
            hm.eff (Eff.feed rfl rfl rfl id (.nsm raw) (by intro h; cases h)))
          first
            | exact prior
            | exact prior.eff (Eff.keep rfl rfl rfl (fun v => by
                simp only [Bool.and_eq_true] at v; exact v.1.1))
        clear nsm))

set_option maxHeartbeats 1600000 in
/-- A PID 1 truncating open that returned ends the session. -/
theorem observe_truncate (model : Model) (a : Monitor) (e : Edge) {c : Call} {n : Int}
    (call : e.call = some c) (pid : c.tid = pid1) (nr : c.nr = 2)
    (flags : c.args.arg2 = 0x80201) (result : c.result = some n) :
    (observe model a e).valid = false ∨ stage (observe model a e).session = .done := by
  observe_loops model a e next current
  all_goals
    rw [call]
    cases phase : next.session.phase <;> simp [pid, nr, flags, result, phase]
  all_goals first
    | exact .inr (feed_done _ _ (by intro h; cases h) (fatal_done next))
    | exact .inr (feed_done _ _ (by intro h; cases h) (by simp [stage, cls, Stage.of, phase]))

/-- What a returned PID 1 write to inode 7 leaves, after the edge's inputs: an invalid
monitor, or a handler result from a phase that is writing a chunk. -/
def WriteOut (next : Monitor) (e : Edge) (c : Call) (n : Int) (x : Monitor) : Prop :=
  x.valid = false ∨ ((∃ kw keys j, next.session.phase = .writing kw keys j) ∧
    (x = FileStep next e c n ∨
      ∃ i q, next.active = some i ∧ next.attempts[i]? = some q ∧ x = RequestStep next q e c n))

set_option maxHeartbeats 1600000 in
/-- A returned PID 1 write to inode 7 reaches a handler while a chunk is being written. -/
theorem observe_model_write (model : Model) (a : Monitor) (e : Edge) {c : Call} {f : OpenFile}
    {n : Int} (call : e.call = some c) (pid : c.tid = pid1) (nr : c.nr = 1)
    (file : e.callFile c = some f) (target : f.target = .file 7) (result : c.result = some n) :
    ∃ next, Gen a next ∧ WriteOut next e c n (observe model a e) := by
  observe_loops model a e next current
  all_goals
    refine ⟨next, current, ?_⟩
    unfold WriteOut
    rw [call]
    cases phase : next.session.phase <;> simp [pid, nr, file, target, result, phase]
  all_goals
    split
    · exact .inl rfl
    · split
      · rename_i i active
        split
        · rename_i q found
          first
            | exact .inr (.inr ⟨i, rfl, q, found, rfl⟩)
            | exact .inr (.inr ⟨i, active, q, found, rfl⟩)
        · exact .inr (.inl rfl)
      · exact .inr (.inl rfl)

end ProvableZdr.Gate.Proof.Files
