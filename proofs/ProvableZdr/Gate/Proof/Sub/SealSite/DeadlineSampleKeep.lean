import ProvableZdr.Gate.Proof.Sub.ExecIsolation.SampleKeep
import ProvableZdr.Gate.Proof.Machine.HistoryInduction
namespace ProvableZdr.Gate.Proof.Sub.SealSite.DeadlineProof
open Spec Spec.Gate LinuxUser ExecIsolation.SampleKeep
open Pid1OpenSites.Launch (monAt_snoc)
open Lean in
local macro "obsFn%" n:ident : term =>
  pure (mkIdent (mkPrivateNameCore `ProvableZdr.Spec.Gate.Observation (`ProvableZdr.Spec.Gate ++ n.getId)))

/-- The parent's syscall numbers from its checked clock calculation to the release stores. -/
abbrev Allowed (nr : Nat) : Prop := nr = 57 ∨ nr = 3 ∨ nr = 230 ∨ nr = 62 ∨ nr = 61 ∨ nr = 0

set_option maxHeartbeats 2000000 in
theorem sampled_request {i v : Nat} {a : Monitor} {q : Attempt} {e : Edge} {c : Call} {n : Int}
    (k : Sampled i v a) (nr : Allowed c.nr) :
    Sampled i v ((obsFn% requestStep) a q e c n) := by
  obtain ⟨tid, number, args, result⟩ := c
  dsimp only at nr
  rw [obsFn% requestStep.eq_def]
  rcases nr with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only []
    repeat' split
  all_goals try simp only [run_pure]
  all_goals first
    | exact k
    | (refine sampled_modify ?_ _ (fun _ => rfl); exact k)
    | (refine sampled_feed ?_ _ (by intro _ h; cases h); exact k)
    | (refine sampled_feed ?_ _ (by intro _ h; cases h); refine sampled_modify ?_ _ (fun _ => rfl); exact k)

set_option maxHeartbeats 3000000 in
/-- Each measured call from the fork to the release store preserves the active attempt and its clock sample. -/
theorem sampled_observe {i v : Nat} {a : Monitor} {e : Edge} (k : Sampled i v a)
    (calls : ∀ c, e.call = some c → c.tid = pid1 → Allowed c.nr) :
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
      rcases nr with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Nat.reduceBEq, Bool.false_or,
          Bool.or_false, Bool.false_and]
        repeat' split
      all_goals try simp only [run_pure]
      all_goals first
        | exact kb2
        | (refine sampled_feed ?_ _ (by intro _ h; cases h); exact kb2)
        | (refine sampled_feed ?_ _ (by intro _ h; cases h); refine sampled_feed ?_ _ (by intro _ h; cases h); exact kb2)
        | exact sampled_request kb2 (by simp [Allowed])
        | (exfalso; obtain ⟨_, hq, _⟩ := kb2.2; simp_all)
    · have other : (c.tid != pid1) = true := bne_iff_ne.mpr tid
      simp only [other, ↓reduceIte]
      repeat' split
      all_goals try simp only [run_pure]
      all_goals exact kb2

/-- Along the measured fork, sleep, kill, wait and read paths the active index and clock sample are kept. -/
theorem sampled_along {pre tail : List Edge} {i v : Nat} (k : Sampled i v (monAt installed pre))
    (calls : ∀ e ∈ tail, ∀ c, e.call = some c → c.tid = pid1 → Allowed c.nr) :
    Sampled i v (monAt installed (pre ++ tail)) := by
  induction tail generalizing pre with
  | nil => simpa using k
  | cons e rest ih =>
    have step : Sampled i v (monAt installed (pre ++ [e])) := by
      rw [monAt_snoc]
      exact sampled_observe k (calls e List.mem_cons_self)
    have := ih step (fun x mem => calls x (List.mem_cons_of_mem _ mem))
    simpa using this

end ProvableZdr.Gate.Proof.Sub.SealSite.DeadlineProof
