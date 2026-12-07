import ProvableZdr.Gate.Proof.Machine.ResumeTrace
import ProvableZdr.Gate.Proof.Machine.KernelFrame.StackRetries

namespace ProvableZdr.Gate.Proof.Quiet.Retry
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Resume Transfers

/-- An accepted wait either runs in place or selects the task, runs the wait, records the outcome,
and releases the wait's references. `resumeStep` has no message-batch continuation
(`Socket.Msghdr.afterResume` is gone); the `batch` premise is kept as the identity continuation so
the per-wait frames keep their shape. -/
inductive Trace (k u : KernelData) (tid : Tid) (t : Task) (e : SyscallEntry) (w : Wait) : Prop
  | inPlace {op c last v} :
    (waitOperations tid t e w).resume = .inPlace op →
    c.kernel = k → op.run c = .ok (v,last) → last.kernel = u → Trace k u tid t e w
  | selected {op c mid out after final recorded events} :
    ChosenBody tid t e w op → c.kernel = started k tid t e → op.run c = .ok (out,mid) →
    (pure out : SysM Outcome).run mid = .ok (final,after) →
    Resume.Recorded w e after.kernel final recorded →
    (let last := {recorded with current := restoredSelection k recorded final}
     last.releaseOpenFilesChecked (w.releaseOrder last.openFileHeld)) = .ok (u,events) →
    Trace k u tid t e w

/-- `readIfNext` reads the answers only. -/
private theorem readIf (a : Answer) : Walk.Reads (readIfNext a) := by
  unfold readIfNext peekAnswer?
  refine Walk.Reads.bind (Walk.Reads.bind Walk.Reads.getState (fun _ => Walk.Reads.ret _)) (fun _ => ?_)
  split
  · exact Walk.Reads.ret _
  · exact Walk.Reads.bind
      (show Walk.Reads (readAnswer >>= fun _ => pure ()) from
        Walk.Reads.bind Walk.Reads.answer (fun _ => Walk.Reads.ret _))
      (fun _ => Walk.Reads.ret _)

private theorem interruptAnswer {opt : Option (SysM Outcome)} {ctx mid : Context} {r}
    (ran : ((do
      let some body := opt | return none
      if !(← readIfNext .interrupt) then return none
      return some body) : SysM (Option (SysM Outcome))).run ctx = .ok (r,mid)) :
    mid.kernel = ctx.kernel ∧ ∀ body, r = some body → opt = some body := by
  cases opt with
  | none => cases ran; exact ⟨rfl, fun _ h => by cases h⟩
  | some b =>
    obtain ⟨flag, c1, read, tail⟩ := run_bind_ok ran
    have same : c1.kernel = ctx.kernel := readIf _ read
    try dsimp only at tail
    split at tail <;> cases tail
    · exact ⟨same, fun _ h => by cases h⟩
    · exact ⟨same, fun _ h => by cases h; rfl⟩

private theorem run_else {α β : Type} {c : Prop} [Decidable c] {err : Stop} {f : α → SysM β}
    {y : SysM β} {ctx last : Context} {v : β}
    (ran : (if c then (throw err : SysM α) >>= f else y).run ctx = .ok (v, last)) :
    y.run ctx = .ok (v, last) := by
  split at ran
  · obtain ⟨_, _, bad, _⟩ := run_bind_ok ran
    cases bad
  · exact ran

private theorem run_then {α β : Type} {c : Prop} [Decidable c] {err : Stop} {f : α → SysM β}
    {y : SysM β} {ctx last : Context} {v : β}
    (ran : (if c then y else (throw err : SysM α) >>= f).run ctx = .ok (v, last)) :
    y.run ctx = .ok (v, last) := by
  split at ran
  · exact ran
  · obtain ⟨_, _, bad, _⟩ := run_bind_ok ran
    cases bad

/-- `resumeStep`'s release tail is the old `setKernelAndEmit` of `releaseOpenFilesChecked`. -/
private theorem finish_released {ctx last : Context} {selected : Option Tid} {wait : Wait} {v : BitVec 64}
    (ran : (do
      match (wait.releaseOrder ({ctx.kernel with current := selected} : KernelData).openFileHeld).foldlM
          (fun (current : KernelData) file => current.releaseOpenFileChecked file)
          ({ctx.kernel with current := selected} : KernelData) with
      | .ok released => setReleased released
      | .error reason => throw (Stop.gap reason)
      pure (0 : BitVec 64)).run ctx = .ok (v, last)) :
    ∃ es, (let final := {ctx.kernel with current := selected}
      final.releaseOpenFilesChecked (wait.releaseOrder final.openFileHeld)) = .ok (last.kernel, es) := by
  cases fold : (wait.releaseOrder ({ctx.kernel with current := selected} : KernelData).openFileHeld).foldlM
      (fun (current : KernelData) file => current.releaseOpenFileChecked file)
      ({ctx.kernel with current := selected} : KernelData) with
  | error reason =>
    rw [fold] at ran
    dsimp only at ran
    first
      | (obtain ⟨_, _, bad, _⟩ := run_bind_ok ran; cases bad)
      | cases ran
  | ok u =>
    rw [fold] at ran
    dsimp only at ran
    obtain ⟨_, _, emit, done_⟩ := run_bind_ok ran
    cases done_
    rw [setReleased_run] at emit
    cases emit
    refine ⟨KernelData.releaseOutputs ctx.kernel u, ?_⟩
    show KernelData.releaseOpenFilesChecked _ _ = _
    unfold KernelData.releaseOpenFilesChecked
    rw [fold]
    rfl

set_option hygiene false in
local macro "impossible_run" : tactic => `(tactic|
  first | (cases tail; done) | (obtain ⟨_, _, bad, _⟩ := run_bind_ok tail; cases bad; done))

set_option hygiene false in
local macro "selected_trace" : tactic => `(tactic|
  (obtain ⟨⟨body, flag⟩, _, pick, tail⟩ := run_bind_ok tail
   cases pick
   dsimp only at tail
   have tail := run_else tail
   obtain ⟨_, _, set, tail⟩ := run_bind_ok tail
   cases set
   obtain ⟨out, mid, call, tail⟩ := run_bind_ok tail
   cases out with
   | returns value =>
     dsimp only at tail
     have tail := run_else tail
     obtain ⟨_, _, changed, tail⟩ := run_bind_ok tail
     obtain ⟨id, task', current', found', kernel'⟩ := run_modifyCurrentTask changed
     obtain ⟨events, rel⟩ := finish_released (run_get_bind tail)
     rw [kernel'] at rel
     exact Trace.selected choice rfl call rfl (.returns _ _ _ current' found') rel
   | blocked =>
     dsimp only at tail
     obtain ⟨cur, _, taskRan, tail⟩ := run_bind_ok tail
     rw [(run_getCurrentTask taskRan).1] at tail
     cases ph : cur.phase with
     | blocked again held =>
       rw [ph] at tail
       dsimp only at tail
       obtain ⟨evs, rel⟩ := finish_released (run_get_bind (run_else tail))
       exact Trace.selected choice rfl call rfl (.blocked _ _ _ (run_getCurrentTask taskRan).2 ph) rel
     | _ => rw [ph] at tail; impossible_run
   | exits =>
     dsimp only at tail
     have tail := run_get_bind (run_then tail)
     obtain ⟨evs, rel⟩ := finish_released (run_get_bind (run_else tail))
     exact Trace.selected choice rfl call rfl .exits rel
   | restores _ _ | executes _ _ => dsimp only at tail; impossible_run))

set_option maxHeartbeats 1800000 in
theorem step {tid : Tid} {ctx last : Context} {v} (ran : (resumeStep tid).run ctx = .ok (v,last)) :
    ∃ t e w, ctx.kernel.task? tid = some t ∧ t.phase = .blocked e w ∧
      Trace ctx.kernel last.kernel tid t e w := by
  unfold resumeStep at ran
  have tail := run_get_bind ran
  clear ran
  dsimp only at tail
  cases hit : ctx.kernel.task? tid with
  | none => rw [hit] at tail; cases tail
  | some task =>
    rw [hit] at tail
    dsimp only at tail
    cases phase : task.phase with
    | blocked entry wait =>
      rw [phase] at tail
      dsimp only at tail
      by_cases selected : (ctx.kernel.current == some tid) = true
      · rw [ite_eq_left selected] at tail; cases tail
      rw [ite_eq_right selected] at tail
      refine ⟨task, entry, wait, rfl, phase, ?_⟩
      cases kind : (waitOperations tid task entry wait).resume with
      | signalOnly b =>
        rw [kind] at tail
        dsimp only at tail
        have choice := ChosenBody.signal kind
        selected_trace
      | asCurrent b =>
        rw [kind] at tail
        dsimp only at tail
        obtain ⟨ans, c, read, tail⟩ := run_bind_ok tail
        have picked := interruptAnswer read
        cases ans with
        | none =>
          dsimp only at tail
          have choice := ChosenBody.retry kind
          selected_trace
        | some i =>
          dsimp only at tail
          have choice := ChosenBody.interrupt (picked.2 i rfl)
          selected_trace
      | inPlace b =>
        rw [kind] at tail
        dsimp only at tail
        obtain ⟨ans, c, read, tail⟩ := run_bind_ok tail
        have picked := interruptAnswer read
        cases ans with
        | none =>
          dsimp only at tail
          exact .inPlace kind picked.1 tail rfl
        | some i =>
          dsimp only at tail
          have choice := ChosenBody.interrupt (picked.2 i rfl)
          selected_trace
    | _ => rw [phase] at tail; cases tail

inductive Sweep (k : KernelData) : KernelData → Prop where
  | skip : Sweep k k
  | ran {c last : Context} {space} : c.kernel = k →
    (Driver.releaseUnheld space).run c = .ok ((),last) → Sweep k last.kernel

/-- A resume edge exposes the source task and wait even when growing the stack takes several attempts. -/
theorem edge {s u : KernelState} {tid answers es}
    (accepted : Engine.step P s (.resume tid answers) = .next u es) :
    ∃ t e w g m, s.external.task? tid = some t ∧ t.phase = .blocked e w ∧
      KernelFrame.Grows s.external g ∧ Trace g m tid t e w ∧ Sweep m u.external := by
  obtain ⟨r, ran, rfl⟩ := resume_cases accepted
  obtain ⟨_, last, body, done_⟩ := run_value ran
  change ∃ _ _ _ _ _, _ ∧ _ ∧ _ ∧ _ ∧ Sweep _ r.kernel
  rw [done_]
  unfold Syscalls.resume at body
  apply KernelFrame.stack_retries (Q := fun _ u => ∃ t e w g m, s.external.task? tid = some t ∧
    t.phase = .blocked e w ∧ KernelFrame.Grows s.external g ∧ Trace g m tid t e w ∧ Sweep m u) _ body
  intro c last v growth ran
  unfold withDriverReleaseOnCompletion at ran
  have tail := run_get_bind ran
  split at tail
  rotate_left
  · cases tail
  obtain ⟨_, mid, retry, tail⟩ := run_bind_ok tail
  obtain ⟨t, e, w, found, phase, trace⟩ := step retry
  have src : s.external.task? tid = some t := by
    simpa only [KernelData.task?, growth.quiet.tasks] using found
  refine ⟨t, e, w, c.kernel, mid.kernel, src, phase, growth, trace, ?_⟩
  have tail := run_get_bind tail
  split at tail
  · obtain ⟨⟨⟩, _, swept, fin⟩ := run_bind_ok tail
    cases fin
    exact .ran rfl swept
  · cases tail; exact .skip

end ProvableZdr.Gate.Proof.Quiet.Retry
