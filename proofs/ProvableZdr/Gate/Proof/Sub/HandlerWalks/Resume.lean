import ProvableZdr.Gate.Proof.Sub.HandlerWalks.ReadQuiet
import ProvableZdr.Gate.Contracts.Reply.NonSendResume
import ProvableZdr.Gate.Contracts.Reply.RepCredit
import ProvableZdr.Gate.LinuxLemmas.Close

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Contracts Contracts.Reply.HandlerEvents

/-- A regular retry temporarily selects the saved task, records its outcome, restores the
selection, and appends exactly the events emitted by releasing its former wait. -/
inductive RegularTrace (op : SysM Syscalls.Outcome) (wait : Wait) (t : Task) (entry : SyscallEntry)
    (initial last : Context) : Prop
  | mk {start mid : Context} {out : Syscalls.Outcome} {committed : KernelData} {events} :
    start.kernel = Resume.started initial.kernel pid1 t entry → start.events = initial.events →
    op.run start = .ok (out,mid) → Resume.Recorded wait entry mid.kernel out committed →
    (let k := {committed with current := Resume.restoredSelection initial.kernel committed out}
     k.releaseOpenFilesChecked (wait.releaseOrder k.openFileHeld)) = .ok (last.kernel,events) →
    last.events = mid.events ++ events → RegularTrace op wait t entry initial last

/-- The end of a resume step: the wait's descriptions are released from the restored selection
and the released sockets' outputs appended. -/
private theorem finish_events {ctx last : Context} {selected : Option Tid} {wait : Wait} {v : BitVec 64}
    (ran : (do
      match (wait.releaseOrder ({ctx.kernel with current := selected} : KernelData).openFileHeld).foldlM
          (fun (current : KernelData) file => current.releaseOpenFileChecked file)
          ({ctx.kernel with current := selected} : KernelData) with
      | .ok released => setReleased released
      | .error reason => throw (Stop.gap reason)
      pure (0 : BitVec 64)).run ctx = .ok (v,last)) :
    ∃ es, (let k := {ctx.kernel with current := selected}
      k.releaseOpenFilesChecked (wait.releaseOrder k.openFileHeld)) = .ok (last.kernel,es) ∧
      last.events = ctx.events ++ es := by
  cases fold : (wait.releaseOrder ({ctx.kernel with current := selected} : KernelData).openFileHeld).foldlM
      (fun (current : KernelData) file => current.releaseOpenFileChecked file)
      ({ctx.kernel with current := selected} : KernelData) with
  | error reason =>
    rw [fold] at ran
    dsimp only at ran
    first
      | (obtain ⟨_,_,bad,_⟩ := Attempt.run_bind_ok ran; cases bad)
      | cases ran
  | ok u =>
    rw [fold] at ran
    dsimp only at ran
    obtain ⟨_,_,emit,ret⟩ := Attempt.run_bind_ok ran
    cases ret
    rw [setReleased_run] at emit
    cases emit
    refine ⟨KernelData.releaseOutputs ctx.kernel u,?_,rfl⟩
    show KernelData.releaseOpenFilesChecked _ _ = _
    unfold KernelData.releaseOpenFilesChecked
    rw [fold]
    rfl

private theorem modify_task_events (f : Task → Task) : KeepsEvents (modifyCurrentTask f) := by
  unfold modifyCurrentTask modifyKernel getCurrent getCurrentTask
  repeat' handler_event_step

local macro "pass_guard " h:ident : term => `( (privconst% ProvableZdr.Gate.Proof.Machine.ChildResume
  ProvableZdr.Gate.Proof.Resume.run_else) $h )

local macro "guard_fails " h:ident : term => `( (privconst% ProvableZdr.Gate.Proof.Machine.ChildResume
  ProvableZdr.Gate.Proof.Resume.run_else_guard) $h )

set_option maxHeartbeats 1700000 in
theorem regular_trace {ctx last : Context} {t entry wait op v}
    (found : ctx.kernel.task? pid1 = some t) (phase : t.phase = .blocked entry wait)
    (away : ctx.kernel.current ≠ some pid1) (quiet : t.signalPending = false)
    (which : (waitOperations pid1 t entry wait).resume = .asCurrent op)
    (gate : GateWait wait)
    (shape : ∀ {c next : Context} {o}, op.run c = .ok (o,next) → Sink.ReturnedOrBlocked o)
    (ran : (resumeStep pid1).run ctx = .ok (v,last)) : RegularTrace op wait t entry ctx last := by
  unfold resumeStep at ran
  have tail := Transfers.run_get_bind ran
  dsimp only at tail
  rw [found] at tail
  dsimp only at tail
  rw [phase] at tail
  dsimp only at tail
  rw [ite_eq_right (show ¬ (ctx.kernel.current == some pid1) = true from fun h => away (beq_iff_eq.mp h)),which] at tail
  dsimp only at tail
  obtain ⟨picked,c0,answer,tail⟩ := Attempt.run_bind_ok tail
  cases picked with
  | some other =>
    dsimp only at tail
    obtain ⟨_,_,first,tail⟩ := Attempt.run_bind_ok tail
    cases first
    dsimp only at tail
    exact absurd (by simp [quiet]) (guard_fails tail)
  | none =>
    have same : c0 = ctx := by
      split at answer
      · obtain ⟨g,m,rg,rest⟩ := Attempt.run_bind_ok answer
        cases g
        · cases Attempt.readIfNext_false_run rg
          simp only [Bool.not_false,ite_true] at rest
          exact (Attempt.pure_run rest).2
        · simp only [Bool.not_true,Bool.false_eq_true,ite_false] at rest
          cases (Attempt.pure_run rest).1
      · exact (Attempt.pure_run answer).2
    have pickedEvents : c0.events = ctx.events := by rw [same]
    dsimp only at tail
    obtain ⟨_,_,first,tail⟩ := Attempt.run_bind_ok tail
    cases first
    dsimp only at tail
    have tail := pass_guard tail
    obtain ⟨_,_,installed,tail⟩ := Attempt.run_bind_ok tail
    cases installed
    obtain ⟨out,mid,body,tail⟩ := Attempt.run_bind_ok tail
    rcases shape body with ⟨value,rfl⟩ | rfl
    · dsimp only at tail
      have tail := pass_guard tail
      obtain ⟨_,c6,modifyRan,tail⟩ := Attempt.run_bind_ok tail
      obtain ⟨tid,old,selected,found',kernel⟩ := Attempt.modifyCurrentTask_run modifyRan
      have events := modify_task_events _ modifyRan
      have tail := Transfers.run_get_bind tail
      obtain ⟨es,released,append⟩ := finish_events tail
      refine .mk (start := {c0 with kernel := Resume.started ctx.kernel pid1 t entry}) rfl pickedEvents body
        (.returns _ _ _ selected found') ?_ (events ▸ append)
      rw [kernel] at released
      exact released
    · dsimp only at tail
      obtain ⟨cur,c5,curRan,tail⟩ := Attempt.run_bind_ok tail
      obtain ⟨same,lookup⟩ := Attempt.getCurrentTask_run curRan
      rw [same] at tail
      cases saved : cur.phase <;> rw [saved] at tail <;> try contradiction
      case blocked en w =>
        dsimp only at tail
        have tail := pass_guard tail
        have tail := Transfers.run_get_bind tail
        obtain ⟨es,released,append⟩ := finish_events tail
        exact .mk (start := {c0 with kernel := Resume.started ctx.kernel pid1 t entry}) rfl pickedEvents body (.blocked _ _ _ lookup saved) released append
      all_goals first
        | (dsimp only at tail; cases tail; done)
        | (dsimp only at tail; obtain ⟨_,_,bad,_⟩ := Attempt.run_bind_ok tail; cases bad)

private theorem grown_body {α : Type} {op : SysM α} {ctx last : Context} {v}
    {base : KernelData} (grew : KernelFrame.Grows base ctx.kernel) (run : (growingStacks op).run ctx = .ok (v,last)) :
    ∃ c final : Context, KernelFrame.Grows base c.kernel ∧ c.events = ctx.events ∧
      op.run c = .ok (v,final) ∧ last.events = final.events ∧ last.kernel = final.kernel := by
  unfold growingStacks at run
  dsimp only [StateT.run] at run
  generalize hf : ctx.answers.length + 1 = fuel at run
  generalize hk : ctx.kernel = k at run grew
  generalize ha : ctx.answers = answers at run
  clear hf hk ha
  induction fuel generalizing k answers with
  | zero => contradiction
  | succ fuel ih =>
    conv at run => lhs; whnf
    split at run
    · dsimp only at run
      split at run
      · exact ih _ (grew.grow _ _ _ _ (by assumption)) _ run
      · contradiction
    · rename_i val next actual
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj run)
      exact ⟨⟨k,answers,ctx.events,some [],ctx.cpu⟩,next,grew,rfl,actual,rfl,rfl⟩
    · contradiction

/-- The kernel's outer retry driver grows the stack, runs a single accepted step, and may
sweep drivers. It keeps the step's events and NSM requests. Without KVM it keeps the full kernel. -/
theorem resume_envelope {k : KernelData} {answers cpu r}
    (run : Syscalls.run k answers (Syscalls.resume pid1) cpu = .ok r) :
    ∃ start mid v, KernelFrame.Grows k start.kernel ∧ start.events = [] ∧
      (resumeStep pid1).run start = .ok (v,mid) ∧ r.events = mid.events ∧
      r.kernel.drivers.nsmRequests = mid.kernel.drivers.nsmRequests ∧ (VM.NoKvm mid.kernel → r.kernel = mid.kernel) := by
  unfold Syscalls.run runOutcome at run
  simp only [StateT.run_map] at run
  cases done_ : (Syscalls.resume pid1).run ⟨k,answers,[],none,cpu⟩ with
  | error stop => simp [done_,Bind.bind,Except.bind,Functor.map,Except.map] at run
  | ok pair =>
    obtain ⟨v,last⟩ := pair
    simp only [done_,Bind.bind,Except.bind,Functor.map,Except.map] at run
    split at run <;> try contradiction
    cases run
    obtain ⟨start,finished,grew,empty,wrapped,events,kernel⟩ := grown_body KernelFrame.Grows.refl done_
    rw [events,kernel]
    unfold withDriverReleaseOnCompletion at wrapped
    have tail := Transfers.run_get_bind wrapped
    dsimp only at tail
    split at tail
    rotate_left
    · contradiction
    obtain ⟨result,mid,actual,tail⟩ := Attempt.run_bind_ok tail
    have tail := Transfers.run_get_bind tail
    refine ⟨start,mid,result,grew,empty,actual,?_⟩
    split at tail
    · obtain ⟨⟨⟩,next,sweep,ret⟩ := Attempt.run_bind_ok tail
      cases ret
      refine ⟨Cleanup.OpenEvents.driver_events sweep,Nsm.driver sweep,?_⟩
      intro clean
      have skip (space) : (Driver.releaseUnheld space).run mid = .ok ((),mid) :=
        VM.releaseUnheld_run_of_allKvmReferenced space mid clean.allKvmReferenced
      rw [skip] at sweep
      cases sweep
      rfl
    · cases tail
      exact ⟨rfl,rfl,fun _ => rfl⟩

end ProvableZdr.Gate.Proof.Sub.HandlerWalks
