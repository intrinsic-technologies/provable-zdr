import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.Observe
import ProvableZdr.Gate.Proof.Machine.HistoryInduction
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PostFork

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain
open Spec Spec.Gate LinuxUser Pid1OpenSites.Launch

/-- The saved read under a marked or unmarked attempt uses a pipe. -/
def ReadPipeAt (marked : Bool) : Prop :=
  ∀ {h s w task entry i q}, Invariant installed h s w → SavedCall h s task entry 0 →
    Active h i q → q.marker.isSome = marked →
    ∃ file id, savedFile s task entry = some file ∧ file.target = .pipe id

theorem ReadPipeAt.file {marked h w} {e : Edge} {c i q} (supply : ReadPipeAt marked)
    (inv : Invariant installed h e.before w) (site : siteAt h e.before = .launch)
    (cs : CallStep h e c i q) (nr : c.nr = 0) (kind : q.marker.isSome = marked) :
    ∃ file id, e.callFile c = some file ∧ file.target = .pipe id := by
  obtain ⟨task,entry,saved,_,file⟩ := HandlerWalks.saved_of_call site cs.call cs.tid
  rw [nr] at saved
  obtain ⟨f,id,lookup,target⟩ := supply inv saved cs.active kind
  exact ⟨f,id,file.trans lookup,target⟩

set_option quotPrecheck false in
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep

/-- A nonnegative pipe read accepted by the monitor is a marker, an output chunk, or EOF.
The monitor checks the actual pipe against the attempt before accepting any of the three. -/
theorem readRow_of_valid {h e c i q n f id}
    (valid : (monAt installed (h ++ [e])).valid = true) (silent : Silent h e c i q)
    (nr : c.nr = 0) (result : c.result = some n) (nonneg : 0 ≤ n)
    (file : e.callFile c = some f) (target : f.target = .pipe id) :
    ∃ update, ReadRow e c (monAt installed h) q n update := by
  have checks : Checks (monAt installed h) e c q := by
    refine ⟨by simp [nr, launchNumbers], fun _ f' found => ⟨id, ?_⟩, by simp [nr], by simp [nr],
      by simp [nr]⟩
    cases Option.some.inj (file.symm.trans found)
    exact target
  rw [monAt_request silent checks result] at valid
  change (RequestStep (monAt installed h) q e c n).valid = true at valid
  rw [privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep.eq_def] at valid
  have notIntr : (n == -4) = false := beq_eq_false_iff_ne.mpr (by omega)
  simp [nr, file, target, notIntr, Int.not_lt.mpr nonneg] at valid
  cases waited : q.waited with
  | none => simp [waited] at valid
  | some status =>
    by_cases zero : c.args.arg3 = 0
    · simp [waited, zero] at valid
    cases returned : returnedBytes e c c.args.arg2 with
    | none => simp [waited, returned] at valid
    | some bytes =>
      have read : SinkRead e c q n id bytes :=
        ⟨⟨f,file,target⟩,nonneg,by simp [waited],zero,returned⟩
      have nonzero : ¬ c.args.arg3 = 0#64 := zero
      simp [waited, nonzero, returned] at valid
      split at valid
      · rename_i marker
        exact ⟨_,.marker read marker.1.1 marker.1.2 marker.2⟩
      split at valid
      · contradiction
      rename_i both
      have pipe : q.pipes[1]? = some id :=
        Classical.byContradiction (fun no => both (.inl no))
      have drained : q.drained = false := Bool.eq_false_iff.mpr (fun yes => both (.inr yes))
      cases marked : q.marker with
      | none => simp [marked] at valid
      | some m =>
        simp only [marked] at valid
        by_cases pos : 0 < n
        · exact ⟨_,.output read pipe drained marked pos⟩
        simp only [ite_eq_right pos] at valid
        cases kill : q.kill with
        | none => simp [kill] at valid
        | some k =>
          simp only [kill] at valid
          split at valid
          · contradiction
          rename_i ok
          exact ⟨_,.eof read pipe drained marked (by omega) kill (by omega)⟩

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain
