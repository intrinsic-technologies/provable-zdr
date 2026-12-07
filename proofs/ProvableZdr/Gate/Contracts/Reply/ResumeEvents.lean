import ProvableZdr.Gate.Contracts.Reply.ReleaseEvents

namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate Proof LinuxUser LinuxUser.Syscalls HandlerEvents
namespace ResumeEvents

private abbrev Safe {α : Type} := @PreservesNoStreams α (fun _ => True)

private theorem seq {α β : Type} {a : SysM α} {f : α → SysM β} (x : Safe a) (y : ∀ v, Safe (f v)) :
    Safe (a >>= f) := PreservesNoStreams.bind x (fun _ _ => trivial) y

private theorem chosen {α : Type} {op : SysM α} {ctx last v} (ran : op.run ctx = .ok (v,last))
    (before : NoStreams ctx.events) (frame : Safe op) : NoStreams last.events := frame trivial ran before

private theorem stopFirst {α β : Type} (stop : Stop) (f : α → SysM β) : Safe (throw stop >>= f) := by
  rintro _ _ _ _ ⟨⟩

/-- `resumeStep`'s release tail installs the released kernel with `setReleased`, whose outputs are
socket closes only (`KernelData.mem_releaseOutputs`). -/
private theorem released (k : KernelData) : Safe (setReleased k) := by
  intro ctx v last _ ran old
  rw [setReleased_run] at ran
  cases ran
  intro id bytes mem
  rcases List.mem_append.mp mem with mem | mem
  · exact old id bytes mem
  · obtain ⟨_, eq, -⟩ := KernelData.mem_releaseOutputs mem
    cases eq

/-- `readIfNext` only reads answers. -/
private theorem keepReadIfNext (a : Answer) : KeepsEvents (readIfNext a) := by
  have keepDiscard : KeepsEvents (discard readAnswer : SysM PUnit) := by
    rintro ⟨k,ans,log,failed,cpu⟩ v last ran
    cases ans <;> cases ran <;> rfl
  unfold readIfNext peekAnswer?
  repeat' first | apply keepDiscard | handler_event_step

private theorem afterGet {α : Type} {f : Context → SysM α} {ctx last : Context} {v}
    (ran : ((get : SysM Context) >>= f).run ctx = .ok (v,last)) : (f ctx).run ctx = .ok (v,last) := ran

def startKernel (k : KernelData) (t : Task) (entry : SyscallEntry) :=
  {k with current := some pid1}.setTask pid1 {t with phase := .syscall entry}

set_option maxHeartbeats 1800000 in
/-- With no deliverable signal, a regular resume uses the selected wait body. Restoring the saved
registers and releasing the wait's open descriptions can only append non-stream notifications. -/
theorem asCurrent {ctx last : Context} {t entry wait op v}
    (source : ctx.kernel.task? pid1 = some t) (phase : t.phase = .blocked entry wait)
    (idle : ctx.kernel.current ≠ some pid1) (quiet : t.signalPending = false)
    (which : (waitOperations pid1 t entry wait).resume = .asCurrent op)
    (body : ∀ {c : Context} {r next}, c.kernel = startKernel ctx.kernel t entry →
      op.run c = .ok (r,next) → NoStreams c.events → NoStreams next.events)
    (ran : (resumeStep pid1).run ctx = .ok (v,last)) (old : NoStreams ctx.events) : NoStreams last.events := by
  unfold resumeStep at ran
  have tail := afterGet ran
  dsimp only at tail
  rw [source] at tail
  dsimp only at tail
  rw [phase] at tail
  dsimp only at tail
  rw [if_neg (show ¬ (ctx.kernel.current == some pid1) = true from fun eq => idle (beq_iff_eq.mp eq)),which] at tail
  dsimp only at tail
  obtain ⟨picked,c0,answer,tail⟩ := Attempt.run_bind_ok tail
  have keepAnswerSelection : NoStreams c0.events := by
    apply chosen answer old
    apply PreservesNoStreams.quiet
    repeat' first | apply keepReadIfNext | handler_event_step
  cases picked with
  | some other =>
    dsimp only at tail
    obtain ⟨_,_,first,tail⟩ := Attempt.run_bind_ok tail
    cases first
    simp only [quiet,Bool.not_false,Bool.true_and,ite_true] at tail
    contradiction
  | none =>
    dsimp only at tail
    obtain ⟨_,_,first,tail⟩ := Attempt.run_bind_ok tail
    cases first
    dsimp only at tail
    simp only [Bool.false_and,Bool.false_eq_true,ite_false] at tail
    obtain ⟨_,_,installed,tail⟩ := Attempt.run_bind_ok tail
    cases installed
    obtain ⟨out,next,stepped,tail⟩ := Attempt.run_bind_ok tail
    have later := body rfl stepped keepAnswerSelection
    have task : KeepsEvents getCurrentTask := by unfold getCurrentTask; repeat' handler_event_step
    have modifyTask (f : Task → Task) : KeepsEvents (modifyCurrentTask f) := by
      unfold modifyCurrentTask modifyKernel getCurrent getCurrentTask
      repeat' handler_event_step
    apply chosen tail later
    clear tail
    cases out <;> dsimp only
    all_goals repeat' (try simp only [Bool.false_eq_true,ite_false,ite_true,pure_bind]) <;> first
      | apply released
      | (apply stopFirst; done)
      | (apply PreservesNoStreams.quiet; first | apply modifyTask | exact task | apply keepGet | apply keepPure | apply keepThrow |
          (apply keepModify; intro; rfl))
      | refine seq ?_ (fun _ => ?_)
      | unfold getCurrentTask
      | unfold modifyCurrentTask
      | unfold modifyKernel
      | unfold getCurrent
      | (dsimp only)
      | split

/-- The outer resume runner retries stack growth and sweeps unreferenced drivers after a return.
Neither action sends a stream packet. -/
theorem run {k : KernelData} {answers cpu r} {site : KernelData → Prop}
    (prior : site k)
    (stable : ∀ k id start count perms kind, site k → site (StackGrowth.grow k id start count perms kind))
    (step : PreservesNoStreams site (resumeStep pid1))
    (ran : Syscalls.run k answers (Syscalls.resume pid1) cpu = .ok r) : NoStreams r.events := by
  have wraps : PreservesNoStreams site (withDriverReleaseOnCompletion pid1 (resumeStep pid1)) := by
    intro ctx v last before ok old
    unfold withDriverReleaseOnCompletion at ok
    have tail := afterGet ok
    dsimp only at tail
    split at tail
    rotate_left
    · contradiction
    obtain ⟨value,mid,stepped,tail⟩ := Attempt.run_bind_ok tail
    have after := afterGet tail
    split at after
    · obtain ⟨⟨⟩,_,swept,ret⟩ := Attempt.run_bind_ok after
      cases ret
      exact Cleanup.OpenEvents.driver_events swept ▸ step before stepped old
    · cases after; exact step before stepped old
  unfold Syscalls.run runOutcome at ran
  simp only [StateT.run_map] at ran
  cases got : (Syscalls.resume pid1).run ⟨k,answers,[],none,cpu⟩ with
  | error e => simp [got,Bind.bind,Except.bind,Functor.map,Except.map] at ran
  | ok pair =>
    obtain ⟨v,last⟩ := pair
    simp only [got,Bind.bind,Except.bind,Functor.map,Except.map] at ran
    split at ran <;> try contradiction
    cases ran
    exact PreservesNoStreams.growing stable (@wraps) prior got .nil

end ResumeEvents
end ProvableZdr.Gate.Contracts.Reply
