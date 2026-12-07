import ProvableZdr.Gate.Proof.Sub.PhaseWindows.Writer
import ProvableZdr.Gate.Contracts.Reply.MonitorWindow
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.Effect

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser Contracts.Attempt Contracts.Reply

set_option quotPrecheck false
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep

private theorem request_status {a : Monitor} {q : Attempt} {e c n} {i : Nat} {id : PipeId} {f : OpenFile}
    (active : a.active = some i) (row : a.attempts[i]? = some q) (nr : c.nr = 0)
    (file : e.callFile c = some f) (target : f.target = .pipe id) (nonneg : 0 ≤ n)
    (status : q.pipes[2]? = some id) (distinct : q.pipes[1]? ≠ some id)
    (valid : (RequestStep a q e c n).valid = true) :
    q.marker = none ∧ ∃ q', (RequestStep a q e c n).attempts[i]? = some q' ∧ q'.marker.isSome = true := by
  have intr : (n == -4) = false := beq_eq_false_iff_ne.mpr (by omega)
  have diff : (q.pipes[1]? != some id) = true := bne_iff_ne.mpr distinct
  rw [requestStep_def] at valid ⊢
  simp only [nr,file,target,intr,Bool.false_eq_true,ite_false,Int.not_lt.mpr nonneg,status,
    beq_self_eq_true,Bool.true_and,diff,Bool.true_or,ite_true,Id.run] at valid ⊢
  cases wait : q.waited <;> simp only [wait] at valid ⊢
  · cases valid
  split at valid
  · cases valid
  rename_i count
  rw [ite_eq_right count]
  cases copied : returnedBytes e c c.args.arg2 <;> simp only [copied] at valid ⊢
  · cases valid
  split at valid
  · rename_i good
    rw [ite_eq_left good]
    rename_i bs
    refine ⟨?_,{q with marker := some bs},?_,rfl⟩
    · simp only [Bool.and_eq_true,Option.isNone_iff_eq_none] at good
      exact good.1
    · change ((privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt) a _).attempts[i]? = _
      simp [modifyAttempt_get,active,row]
  · cases valid

/-- A valid nonnegative status read requires an unset marker and sets it.
The socket and NSM parts of the observer cannot change the active row on this call. -/
theorem parent_status_read {h : List Edge} {e : Edge} {c : Call} {f : OpenFile} {id : PipeId}
    {i : Nat} {q : Attempt} {n : Int} (seen : e.call = some c) (who : c.tid = pid1)
    (nr : c.nr = 0) (file : e.callFile c = some f) (target : f.target = .pipe id)
    (result : c.result = some n) (nonneg : 0 ≤ n) (valid : (monAt installed (h ++ [e])).valid = true)
    (active : (monAt installed h).active = some i) (row : (monAt installed h).attempts[i]? = some q)
    (status : q.pipes[2]? = some id) (distinct : q.pipes[1]? ≠ some id) :
    q.marker = none ∧ ∃ q', (monAt installed (h ++ [e])).attempts[i]? = some q' ∧ q'.marker.isSome = true := by
  have nonsocket : (e.call.bind (e.callFile ·)).bind installed.vsock.socketId = none := by
    simp [seen,file,installed,vsockAPI,target]
  have packets := Sub.PhaseWindows.packets_nonsocket nonsocket (valid_before_packets valid)
  unfold Contracts.Reply.packets at packets
  simp only [Id.run,bind_pure] at packets
  rw [(cutMon_snoc h e).2.2.2] at valid
  rw [(cutMon_snoc h e).1]
  unfold observe at valid ⊢
  simp only [Id.run] at valid ⊢
  erw [packets] at valid ⊢
  have nil := nsm_quiet seen (by omega)
  have noPeer := Pid1OpenSites.Launch.peer_pipe e.before target
  cases ns : installed.nsm.observe e with
  | mk req replies =>
    obtain rfl : replies = [] := by simpa [ns] using nil
    cases req <;>
      simp [ns,seen,who,nr,file,active,row,result,bind,pure,forIn,noPeer] at valid ⊢
    all_goals
      cases phase : (monAt installed h).session.phase <;> simp only [phase] at valid ⊢
      all_goals first
        | exact request_status active row nr file target nonneg status distinct valid
        | exact request_status (a := {monAt installed h with active := some i, valid := false})
            rfl row nr file target nonneg status distinct valid

end ProvableZdr.Gate.Proof.Sub.ChildExec
