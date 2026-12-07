import ProvableZdr.Gate.Proof.Machine.Quiet.RestLiveDrain
import ProvableZdr.Gate.Proof.Machine.Quiet.RestOverflow

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUserPrelude Contracts.Attempt
set_option quotPrecheck false
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed
local notation "ModifyAttempt" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt

private theorem engine_feed_rows (a : Monitor) {i} (active : a.active = some i) (status marker output) :
    (Feed a (.engine status marker output)).attempts = a.attempts := by
  rw [feed_def]
  simp only [Id.run, pure]
  repeat' split
  all_goals first | rfl | simp_all

private theorem pipe_read_changes {a : Monitor} {e : Edge} {c : Call} {f : OpenFile}
    {p : PipeId} {bytes : ByteArray} {i : Nat} {q : Attempt}
    (active : a.active = some i) (row : a.attempts[i]? = some q)
    (nr : c.nr = 0) (file : e.callFile c = some f) (pipe : f.target = .pipe p)
    (count : c.args.arg3 ≠ 0) (copied : returnedBytes e c c.args.arg2 = some bytes)
    (valid : (RequestStep a q e c (Int.ofNat bytes.size)).valid = true)
    (same : (RequestStep a q e c (Int.ofNat bytes.size)).attempts[i]? = some q) : False := by
  have modified (f : Attempt → Attempt) (atQ : (ModifyAttempt a f).attempts[i]? = some q) :
      f q = q := by
    simpa only [modifyAttempt_get, active, ↓reduceIte, row, Option.map_some, Option.some.injEq] using atQ
  simp only [request_step_eq, nr, Id.run, file, pipe] at valid same
  simp only [show (Int.ofNat bytes.size == -4) = false by simp, Bool.false_eq_true,
    show ¬ Int.ofNat bytes.size < 0 from Int.not_lt.mpr (Int.natCast_nonneg _), ↓reduceIte, beq_eq_false_iff_ne.mpr count, copied] at valid same
  cases waited : q.waited with
  | none => simp [waited] at valid
  | some status =>
    simp only [waited, pure] at valid same
    split at same
    · rename_i statusRead
      have eq := congrArg Attempt.marker (modified _ same)
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at statusRead
      change some bytes = q.marker at eq
      rw [statusRead.1.2] at eq
      contradiction
    · rename_i noStatus
      simp only [noStatus] at valid
      split at same
      · rename_i bad
        simp [bad] at valid
      · rename_i good
        simp only [good] at valid
        cases marked : q.marker with
        | none => simp [marked] at valid
        | some marker =>
          simp only [marked] at valid same
          split at same
          · rename_i positive
            have eq := congrArg (fun r : Attempt => r.output.size) (modified _ same)
            change (q.output ++ bytes).size = q.output.size at eq
            rw [ByteArray.size_append] at eq
            have positiveSize : 0 < bytes.size := by simpa using positive
            omega
          · rename_i zero
            simp only [zero, ↓reduceIte] at valid
            cases kill : q.kill with
            | none => simp [kill] at valid
            | some k =>
              simp only [kill] at valid same
              split at same
              · rename_i badKill
                simp [badKill] at valid
              · rw [engine_feed_rows _ (by rw [modifyAttempt_active _ active]; exact active)] at same
                have eq := congrArg Attempt.drained (modified _ same)
                change true = q.drained at eq
                simp [eq.symm] at good

/-- A successful PID-1 pipe read under an active attempt changes the marker, output
length or EOF flag. A quiet edge cannot contain such a read, even when its result is zero. -/
theorem quiet_sinkRead_none {h s w d u es} (inv : Invariant installed h s w)
    (quiet : NoEmission h s d u es) {i q} (active : (monAt installed h).active = some i)
    (row : (monAt installed h).attempts[i]? = some q) (reader : OpenFileId) (sink : PipeId) :
    sinkRead? reader sink ⟨s,d,u,es⟩ = none := by
  cases read : sinkRead? reader sink ⟨s,d,u,es⟩ with
  | none => rfl
  | some bytes =>
    obtain ⟨c, f, call, who, nr, file, pipe, count, copied⟩ := sinkRead_call read
    have result := returned_count copied
    let a := monAt installed h
    let e := Edge.mk s d u es
    have dispatch : observe installed a e = RequestStep a q e c (Int.ofNat bytes.size) := by
      change e.call = some c at call
      change e.callFile c = some f at file
      change a.active = some i at active
      change a.attempts[i]? = some q at row
      have out : e.events.filterMap installed.vsock.output = [] := quiet.1
      have nsm : installed.nsm.observe e = ([],[]) := quiet.2.1
      simp [observe, call, who, nr, file, Sub.KfFields.SinkMonitor.pipe_peer e.before pipe,
        result, out, nsm, active, row, Id.run, bind, pure, forIn]
      split <;> rfl
    have kept := kept_of_quiet quiet
    exact (pipe_read_changes active row nr file pipe count copied
      (dispatch ▸ kept.valid.trans inv.endpoint.monitor)
      (dispatch ▸ (kept.attempts ▸ row))).elim

end ProvableZdr.Gate.Proof.QuietRest
