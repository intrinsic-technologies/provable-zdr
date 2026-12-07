import ProvableZdr.Gate.Proof.Launch.AttemptMonitorHistory
import ProvableZdr.Gate.Contracts.Attempt.InputClose
import ProvableZdr.Gate.LinuxLemmas.Socket

/-! # The monitor forbids PID 1 to write or drain a pipe while the child runs

`observe` admits a PID-1 `write` on a pipe only on the active attempt's input pipe before the
attempt's clock is read (`observe_pipe_write`), and `requestStep` admits a PID-1 `read` on a pipe
that returns data only after the attempt's wait (`observe_pipe_read`). -/

namespace ProvableZdr.Gate.Proof.Sub.KfFields.SinkMonitor
open Spec Spec.Gate LinuxUser LinuxUserPrelude
open Contracts.Attempt Launch

set_option quotPrecheck false
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep

/-- The monitor after one more edge. -/
theorem monAt_append (h : List Edge) (e : Edge) :
    monAt installed (h ++ [e]) =
      {observe installed (monAt installed h) e with pos := (monAt installed h).pos + 1} := by
  simp [monAt, monitor, List.foldl_append]

/-- The active attempt is `q`, at index `i`. -/
def Kept (i : Nat) (q : Attempt) (b : Monitor) : Prop :=
  b.active = some i ∧ b.attempts[i]? = some q

theorem kept_feed_nsm {i : Nat} {q : Attempt} {b : Monitor} (h : Kept i q b) (raw : ByteArray) :
    Kept i q (Feed b (.nsm raw)) := by
  obtain ⟨act, get⟩ := h
  rw [feed_def]
  simp only [Id.run, pure]
  repeat' split
  all_goals first | exact ⟨act, get⟩ | simp_all

theorem pipe_socketId {f : OpenFile} {id : PipeId} (pipe : f.target = .pipe id) :
    installed.vsock.socketId f = none := by
  simp [installed, vsockAPI, pipe]

theorem pipe_peer (s : KernelState) {f : OpenFile} {id : PipeId} (pipe : f.target = .pipe id) :
    installed.vsock.peer s f = none := by
  simp [installed, vsockAPI, pipe, KernelData.socketForTarget?, bind, Option.bind]

/-- A valid monitor admitted the PID-1 pipe write only on the input pipe, before the clock. -/
def WriteOk (id : PipeId) (q : Attempt) (b : Monitor) : Prop :=
  b.valid = true → (q.pipes[0]? == some id && q.t.isNone) = true

theorem observe_pipe_write {a : Monitor} {e : Edge} {c : Call} {f : OpenFile} {id : PipeId}
    {i : Nat} {q : Attempt} (act : a.active = some i) (get : a.attempts[i]? = some q)
    (call : e.call = some c) (tid : c.tid = pid1) (nr : c.nr = 1)
    (file : e.callFile c = some f) (pipe : f.target = .pipe id) :
    WriteOk id q (observe installed a e) := by
  unfold ProvableZdr.Spec.Gate.observe
  unfold Id.run
  repeat inv_have_step
  refine forIn_change (P := Kept i q) (Q := WriteOk id q) _ _ _ _ ⟨act, get⟩ ?_ ?_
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
      refine forIn_change (P := Kept i q) (Q := WriteOk id q) _ _ _ _ hb
        (fun raw b' hb' => kept_feed_nsm hb' raw) ?_
      intro b hb
      obtain ⟨act', get'⟩ := hb
      by_cases good : (q.pipes[0]? == some id && q.t.isNone) = true
      · intro _; exact good
      · have bad : (q.pipes[0]? == some id && q.t.isNone) = false := Bool.eq_false_iff.mpr good
        intro hv
        simp [call, tid, nr, file, pipe, act', get', bad] at hv
    · intro J hJ
      split
      · exact hJ _ _ hb
      · exact hJ _ _ hb

/-- A valid monitor admitted the PID-1 pipe read returning data only after the wait. -/
def ReadOk (q : Attempt) (b : Monitor) : Prop :=
  b.valid = true → q.waited.isSome = true

theorem observe_pipe_read {a : Monitor} {e : Edge} {c : Call} {f : OpenFile} {id : PipeId}
    {i : Nat} {q : Attempt} {n : Int} (act : a.active = some i) (get : a.attempts[i]? = some q)
    (call : e.call = some c) (tid : c.tid = pid1) (nr : c.nr = 0)
    (file : e.callFile c = some f) (pipe : f.target = .pipe id) (res : c.result = some n)
    (pos : 0 ≤ n) :
    ReadOk q (observe installed a e) := by
  unfold ProvableZdr.Spec.Gate.observe
  unfold Id.run
  repeat inv_have_step
  refine forIn_change (P := Kept i q) (Q := ReadOk q) _ _ _ _ ⟨act, get⟩ ?_ ?_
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
      refine forIn_change (P := Kept i q) (Q := ReadOk q) _ _ _ _ hb
        (fun raw b' hb' => kept_feed_nsm hb' raw) ?_
      intro b hb
      obtain ⟨act', get'⟩ := hb
      cases waited : q.waited with
      | some _ => intro _; simp [waited]
      | none =>
        have neg : ¬ n < 0 := by omega
        have eintr : n ≠ -4 := by omega
        intro hv
        simp [call, tid, nr, file, pipe, act', get', res, pipe_peer e.before pipe, requestStep_def,
          waited, neg, eintr] at hv
        split at hv <;> simp at hv
    · intro J hJ
      split
      · exact hJ _ _ hb
      · exact hJ _ _ hb

/-- While an attempt with a child is active, its clock is set. -/
theorem clock_of_child {h : List Edge} {i : Nat} {q : Attempt} {tid : Tid}
    (get : (monAt installed h).attempts[i]? = some q) (child : q.child = some tid) : q.t.isSome = true :=
  ((closeAt_monitor installed (history h)).wit i q get).clock (by simp [child])

/-- The outstanding child is the active attempt's unwaited child. -/
theorem unwaited_of_outstanding {h : List Edge} {i : Nat} {q : Attempt} {tid : Tid}
    (valid : (monAt installed h).valid = true)
    (act : (monAt installed h).active = some i) (get : (monAt installed h).attempts[i]? = some q)
    (outstanding : outstandingChild h = some tid) : q.waited = none := by
  have eq := outstandingChild_eq_active installed h valid
  rw [outstanding] at eq
  unfold activeChild at eq
  rw [act] at eq
  simp only [Option.bind_some, get] at eq
  cases w : q.waited with
  | none => rfl
  | some _ => simp [w] at eq

/-- While the active attempt has a child, no valid step has PID 1 write a pipe. -/
theorem no_pipe_write {h : List Edge} {e : Edge} {i : Nat} {q : Attempt} {tid : Tid} {c : Call}
    {f : OpenFile} {id : PipeId} (valid : (monAt installed (h ++ [e])).valid = true)
    (act : (monAt installed h).active = some i) (get : (monAt installed h).attempts[i]? = some q)
    (child : q.child = some tid) (call : e.call = some c) (who : c.tid = pid1) (nr : c.nr = 1)
    (file : e.callFile c = some f) (pipe : f.target = .pipe id) : False := by
  rw [monAt_append] at valid
  have ok := observe_pipe_write act get call who nr file pipe valid
  have clock := clock_of_child get child
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at ok
  simp [ok.2] at clock

/-- While the outstanding child is the active attempt's, no valid step has PID 1 read a pipe with
a non-negative result. -/
theorem no_pipe_read {h : List Edge} {e : Edge} {i : Nat} {q : Attempt} {tid : Tid} {c : Call}
    {f : OpenFile} {id : PipeId} {n : Int} (before : (monAt installed h).valid = true)
    (valid : (monAt installed (h ++ [e])).valid = true)
    (act : (monAt installed h).active = some i) (get : (monAt installed h).attempts[i]? = some q)
    (outstanding : outstandingChild h = some tid) (call : e.call = some c) (who : c.tid = pid1)
    (nr : c.nr = 0) (file : e.callFile c = some f) (pipe : f.target = .pipe id)
    (res : c.result = some n) (pos : 0 ≤ n) : False := by
  rw [monAt_append] at valid
  have ok := observe_pipe_read act get call who nr file pipe res pos valid
  rw [unwaited_of_outstanding before act get outstanding] at ok
  simp at ok

end ProvableZdr.Gate.Proof.Sub.KfFields.SinkMonitor
