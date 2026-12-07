import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.Observe

/-! # The active attempt's clock sample is kept

In `observe` (`Spec/Gate/Observation.lean`) the attempt array changes only by `modifyAttempt` on
the active index or by the push of `feed` when no attempt is active, `active` changes only in
`feed` (a completed send of a reply frame clears it, a new request with none active sets it), and
the sample `t` is set only by the `clock_gettime` arm (228) of `requestStep`. A completed send is
fed only on a returned PID-1 `write` to the host socket.

So on an edge whose PID-1 call, if any, is a `fork` (57), a `close` (3) or a `clock_nanosleep`
(230), the monitor keeps the active index and that attempt's sample (`sampled_observe`), with no
check on the edge's socket output or NSM log; `sampled_along` carries it along a history. -/

namespace ProvableZdr.Gate.Proof.Sub.ExecIsolation.SampleKeep
open Spec Spec.Gate LinuxUser
open Pid1OpenSites.Launch (modifyAttempt_active feed_active monAt_snoc)

open Lean in
local macro "obsFn%" n:ident : term =>
  pure (mkIdent (mkPrivateNameCore `ProvableZdr.Spec.Gate.Observation (`ProvableZdr.Spec.Gate ++ n.getId)))

/-- The monitor's active attempt is `i`, and its clock sample is `v`. -/
abbrev Sampled (i v : Nat) (a : Monitor) : Prop :=
  a.active = some i ∧ ∃ q, a.attempts[i]? = some q ∧ q.t = some v

theorem sampled_modify {i v : Nat} {a : Monitor} (k : Sampled i v a) (f : Attempt → Attempt)
    (ft : ∀ x, (f x).t = x.t) : Sampled i v ((obsFn% modifyAttempt) a f) := by
  rw [modifyAttempt_active f k.1]
  obtain ⟨q, found, t⟩ := k.2
  refine ⟨k.1, f q, ?_, (ft q).trans t⟩
  rw [Array.getElem?_modify, ite_eq_left rfl, found]
  rfl

theorem sampled_feed {i v : Nat} {a : Monitor} (k : Sampled i v a) (x : Input)
    (other : ∀ complete, x ≠ .sent complete) : Sampled i v ((obsFn% feed) a x) := by
  rw [feed_active k.1 other]
  exact k

theorem run_pure (x : Monitor) : Id.run (pure x : Id Monitor) = x := rfl

theorem sampled_accept {i v : Nat} {a : Monitor} (k : Sampled i v a) (bs : ByteArray) :
    Sampled i v (acceptBytes a bs) := by
  unfold acceptBytes
  simp only []
  repeat' split
  all_goals try simp only [run_pure]
  all_goals first
    | exact k
    | (refine sampled_modify ?_ _ (fun _ => rfl); exact k)

/-- `requestStep` on a `fork`, a `close` or a `clock_nanosleep` keeps the active attempt's
sample. -/
theorem sampled_request {i v : Nat} {a : Monitor} {q : Attempt} {e : Edge} {c : Call} {n : Int}
    (k : Sampled i v a) (nr : c.nr = 57 ∨ c.nr = 3 ∨ c.nr = 230) :
    Sampled i v ((obsFn% requestStep) a q e c n) := by
  obtain ⟨tid, number, args, result⟩ := c
  dsimp only at nr
  rw [obsFn% requestStep.eq_def]
  rcases nr with rfl | rfl | rfl
  all_goals
    simp only []
    repeat' split
  all_goals try simp only [run_pure]
  all_goals first
    | exact k
    | (refine sampled_modify ?_ _ (fun _ => rfl); exact k)
    | (refine sampled_feed ?_ _ (by intro _ h; cases h); exact k)
    | (refine sampled_feed ?_ _ (by intro _ h; cases h); refine sampled_modify ?_ _ (fun _ => rfl); exact k)

theorem forIn_keeps {α : Type} {P : Monitor → Prop} (xs : List α) (init : Monitor)
    (f : α → Monitor → Id (ForInStep Monitor)) (step : ∀ x y, P y → P (f x y).value)
    (start : P init) : P (forIn xs init f) := by
  induction xs generalizing init with
  | nil => exact start
  | cons x rest ih =>
    rw [List.forIn_cons]
    have next := step x init start
    generalize f x init = r at next
    cases r with
    | done b => exact next
    | yield b => exact ih b next

theorem bind_keeps {P Q : Monitor → Prop} {x : Id Monitor} {k : Monitor → Id Monitor} (hx : P x)
    (hk : ∀ y, P y → Q (k y)) : Q (x >>= k) :=
  hk x hx

set_option maxHeartbeats 1000000 in
/-- One edge whose PID-1 call, if any, is a `fork`, a `close` or a `clock_nanosleep`: the active
index and its sample are kept. -/
theorem sampled_observe {i v : Nat} {a : Monitor} {e : Edge} (k : Sampled i v a)
    (calls : ∀ c, e.call = some c → c.tid = pid1 → c.nr = 57 ∨ c.nr = 3 ∨ c.nr = 230) :
    Sampled i v (observe installed a e) := by
  unfold observe
  dsimp only
  generalize hF : (forIn (List.filterMap installed.vsock.output e.events) a _ : Id Monitor) = a1
  have k1 : Sampled i v a1 := by
    rw [← hF]
    refine forIn_keeps _ _ _ (fun op y ky => ?_) k
    repeat' split
    all_goals try simp only [ForInStep.value_yield, ForInStep.value_done]
    all_goals first
      | exact ky
      | exact sampled_accept ky _
  clear hF
  refine bind_keeps k1 (fun b kb => ?_)
  generalize (!(installed.nsm.observe e).1.isEmpty) = flag
  cases flag
  all_goals first
    | rw [ite_eq_right (by decide)]
    | rw [ite_eq_left rfl]
  all_goals
    refine bind_keeps (forIn_keeps _ _ _ (fun raw y ky => sampled_feed ky (.nsm raw) (by intro _ h; cases h)) kb)
      (fun b2 kb2 => ?_)
  all_goals
    split
    rotate_left
    · exact kb2
    rename_i c call
    by_cases tid : c.tid = pid1
    · have nr := calls c call tid
      obtain ⟨who, number, args, result⟩ := c
      dsimp only at tid nr
      subst tid
      rcases nr with rfl | rfl | rfl
      all_goals
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Nat.reduceBEq, Bool.false_or,
          Bool.or_false, Bool.false_and, Bool.and_false]
        repeat' split
      all_goals try simp only [run_pure]
      all_goals first
        | exact kb2
        | (refine sampled_feed ?_ _ (by intro _ h; cases h); exact kb2)
        | (refine sampled_feed ?_ _ (by intro _ h; cases h); refine sampled_feed ?_ _ (by intro _ h; cases h); exact kb2)
        | exact sampled_request kb2 (by simp)
        | (exfalso; obtain ⟨_, hq, _⟩ := kb2.2; simp_all)
    · have other : (c.tid != pid1) = true := bne_iff_ne.mpr tid
      simp only [other, ↓reduceIte]
      repeat' split
      all_goals try simp only [run_pure]
      all_goals exact kb2

/-- Along a history whose PID-1 calls are `fork`, `close` and `clock_nanosleep`, the active
index and its sample are kept. -/
theorem sampled_along {pre tail : List Edge} {i v : Nat} (k : Sampled i v (monAt installed pre))
    (calls : ∀ e ∈ tail, ∀ c, e.call = some c → c.tid = pid1 → c.nr = 57 ∨ c.nr = 3 ∨ c.nr = 230) :
    Sampled i v (monAt installed (pre ++ tail)) := by
  induction tail generalizing pre with
  | nil => simpa using k
  | cons e rest ih =>
    have step : Sampled i v (monAt installed (pre ++ [e])) := by
      rw [monAt_snoc]
      exact sampled_observe k (calls e List.mem_cons_self)
    have := ih step (fun x mem => calls x (List.mem_cons_of_mem _ mem))
    simpa using this

end ProvableZdr.Gate.Proof.Sub.ExecIsolation.SampleKeep
