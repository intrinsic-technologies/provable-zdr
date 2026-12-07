import ProvableZdr.Gate.Proof.Machine.PrefixResume
import ProvableZdr.Gate.Proof.Machine.Quiet.ResumeTrace

/-! Specialize the execution trace of Quiet.Retry to retain the domain check performed
on an exiting retry. That check distinguishes a completed retry from an intermediate
kernel in which the retrying task still holds its temporary syscall entry. -/

namespace ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhases.Retry
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Resume Transfers

/-- An accepted wait either runs in place or selects the task, runs the wait, records the outcome,
and releases the wait's references. As in `Quiet.Retry.Trace`, the `batch` premise is the identity
continuation: `resumeStep` has no `Socket.Msghdr.afterResume`. -/
inductive Trace (k u : KernelData) (tid : Tid) (t : Task) (e : SyscallEntry) (w : Wait) : Prop
  | inPlace {op c last v} :
    (waitOperations tid t e w).resume = .inPlace op →
    c.kernel = k → op.run c = .ok (v,last) → last.kernel = u → Trace k u tid t e w
  | selected {op c mid out after final recorded events} :
    ChosenBody tid t e w op → c.kernel = started k tid t e → op.run c = .ok (out,mid) →
    (pure out : SysM Outcome).run mid = .ok (final,after) →
    Resume.Recorded w e after.kernel final recorded →
    (final = .exits → (recorded.task? tid).any (·.exitWork.isNone) = false) →
    (let last := {recorded with current := restoredSelection k recorded final}
     last.releaseOpenFilesChecked (w.releaseOrder last.openFileHeld)) = .ok (u,events) →
    Trace k u tid t e w

set_option quotPrecheck false

local notation "interruptAnswer" => (privconst% ProvableZdr.Gate.Proof.Machine.Quiet.ResumeTrace
  ProvableZdr.Gate.Proof.Quiet.Retry.interruptAnswer)
local notation "guardElse" => (privconst% ProvableZdr.Gate.Proof.Machine.Quiet.ResumeTrace
  ProvableZdr.Gate.Proof.Quiet.Retry.run_else)
local notation "guardThen" => (privconst% ProvableZdr.Gate.Proof.Machine.Quiet.ResumeTrace
  ProvableZdr.Gate.Proof.Quiet.Retry.run_then)
local notation "released" => (privconst% ProvableZdr.Gate.Proof.Machine.Quiet.ResumeTrace
  ProvableZdr.Gate.Proof.Quiet.Retry.finish_released)

set_option hygiene false in
local macro "impossible_run" : tactic => `(tactic|
  first | (cases tail; done) | (obtain ⟨_, _, bad, _⟩ := run_bind_ok tail; cases bad; done))

set_option hygiene false in
local macro "selected_trace" : tactic => `(tactic|
  (obtain ⟨⟨body, flag⟩, _, pick, tail⟩ := run_bind_ok tail
   cases pick
   dsimp only at tail
   have tail := guardElse tail
   obtain ⟨_, _, set, tail⟩ := run_bind_ok tail
   cases set
   obtain ⟨out, mid, call, tail⟩ := run_bind_ok tail
   cases out with
   | returns value =>
     dsimp only at tail
     have tail := guardElse tail
     obtain ⟨_, _, changed, tail⟩ := run_bind_ok tail
     obtain ⟨id, task', current', found', kernel'⟩ := run_modifyCurrentTask changed
     obtain ⟨events, rel⟩ := released (run_get_bind tail)
     rw [kernel'] at rel
     exact Trace.selected choice rfl call rfl (.returns _ _ _ current' found') (by intro h; cases h) rel
   | blocked =>
     dsimp only at tail
     obtain ⟨cur, _, taskRan, tail⟩ := run_bind_ok tail
     rw [(run_getCurrentTask taskRan).1] at tail
     cases ph : cur.phase with
     | blocked again held =>
       rw [ph] at tail
       dsimp only at tail
       obtain ⟨evs, rel⟩ := released (run_get_bind (guardElse tail))
       exact Trace.selected choice rfl call rfl (.blocked _ _ _ (run_getCurrentTask taskRan).2 ph) (by intro h; cases h) rel
     | _ => rw [ph] at tail; impossible_run
   | exits =>
     dsimp only at tail
     have tail := run_get_bind (guardThen tail)
     obtain ⟨ok, tail⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.PrefixResume
       ProvableZdr.Gate.Proof.PrefixResume.run_else_ok) tail
     obtain ⟨evs, rel⟩ := released (run_get_bind tail)
     exact Trace.selected choice rfl call rfl .exits (fun _ => by simpa using ok) rel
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

open Quiet.Retry (Sweep)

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

end ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhases.Retry
