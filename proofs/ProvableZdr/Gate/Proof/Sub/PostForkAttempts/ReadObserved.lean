import ProvableZdr.Gate.Proof.Sub.KfFields.SinkMonitor
import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.Output

namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts
open Spec Spec.Gate LinuxUser LinuxUserPrelude Contracts.Attempt Launch KfFields.SinkMonitor
private def Paid (q : Attempt) (e : Edge) (c : Call) (b : Monitor) : Prop :=
  b.valid = true → q.waited.isSome = true ∧ c.args.arg3 ≠ 0 ∧ ∃ bs, returnedBytes e c c.args.arg2 = some bs

/-- A valid nonnegative pipe read always records a buffer of bytes on an
active attempt and has nonzero capacity. This includes marker reads and EOF. -/
theorem paidPipeRead {a : Monitor} {e : Edge} {c : Call} {f : OpenFile} {id : PipeId}
    {i : Nat} {q : Attempt} {n : Int} (act : a.active = some i) (get : a.attempts[i]? = some q)
    (call : e.call = some c) (tid : c.tid = pid1) (nr : c.nr = 0) (file : e.callFile c = some f)
    (pipe : f.target = .pipe id) (res : c.result = some n) (pos : 0 ≤ n)
    (valid : (observe installed a e).valid = true) :
    q.waited.isSome = true ∧ c.args.arg3 ≠ 0 ∧ ∃ bs, returnedBytes e c c.args.arg2 = some bs := by
  suffices shown : Paid q e c (observe installed a e) from shown valid
  unfold ProvableZdr.Spec.Gate.observe
  unfold Id.run
  repeat inv_have_step
  refine forIn_change (P := Kept i q) (Q := Paid q e c) _ _ _ _ ⟨act, get⟩ ?_ ?_
  · intro op b hb
    try simp only []
    repeat' split
    all_goals first
      | exact hb
      | (rename_i h1 _; simp [call, file, pipe_socketId pipe] at h1)
  · intro b hb
    inv_have_step
    split
    change_jp1_step (Kept i q)
    · intro r b hb
      refine forIn_change (P := Kept i q) (Q := Paid q e c) _ _ _ _ hb
        (fun raw b' hb' => kept_feed_nsm hb' raw) ?_
      intro b hb
      obtain ⟨act', get'⟩ := hb
      intro hv
      have neg : ¬n < 0 := by omega
      have eintr : n ≠ -4 := by omega
      have waited : q.waited.isSome := (observe_pipe_read act get call tid nr file pipe res pos) valid
      refine ⟨waited,?_,?_⟩
      · intro zero
        cases hw : q.waited <;> simp [call,tid,nr,file,pipe,act',get',res,pipe_peer e.before pipe,requestStep_def,
          hw,neg,eintr,zero] at hv <;> split at hv <;> simp at hv
      · cases hb : returnedBytes e c c.args.arg2 with
        | some bs => exact ⟨bs,rfl⟩
        | none =>
          cases hw : q.waited <;> simp [call,tid,nr,file,pipe,act',get',res,pipe_peer e.before pipe,requestStep_def,
            hw,neg,eintr,hb] at hv <;> repeat' (first | split at hv | simp_all)
    · intro J hJ
      split
      · exact hJ _ _ hb
      · exact hJ _ _ hb

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts
