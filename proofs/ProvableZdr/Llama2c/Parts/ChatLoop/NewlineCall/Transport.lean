import ProvableZdr.Llama2c.ChatLoop.NativePrompt.Output

namespace ProvableZdr.Llama2c.Parts.ChatLoop.NewlineCall
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat
open Parts.Chat.NativePrompt

private theorem pureRunning {l x} (h : Inspection .pure l x) :
    ∃ t, Running x l.tid t := by
  rcases h.phase with running | pending
  · exact running
  obtain ⟨_, _, _, _, _, call⟩ := pending
  obtain ⟨task, e, found, phase, _⟩ := call.entry
  by_cases pipe : PendingPipe l x.machine e
  · exact (h.pipe e pipe).elim
  · exact (h.other e ⟨_, _, _, _, _, call⟩ pipe ⟨task, found, phase⟩).elim

/-- Preserve the decision-indexed reply history across an ordinary segment,
    including schedules and timer expiries between instructions. -/
theorem logPure {l ds J visits p x dest}
    (leg : Chunk .pure l ds J visits dest p x) :
    Chunk .pure l ds J visits (fun q y => dest q y ∧ NativeReplies l (ds ++ p) (ds ++ q) []) p x := by
  obtain ⟨live, start, step⟩ := leg
  refine ⟨fun q y => live q y ∧ NativeReplies l (ds ++ p) (ds ++ q) [],
    ⟨start, .start⟩, ?_⟩
  rintro q z ⟨hz, log⟩
  obtain ⟨pt, go⟩ := step hz
  refine ⟨pt, fun {d y} stop next eff => ?_⟩
  have after : NativeReplies l (ds ++ p) (ds ++ (q ++ [d])) [] := by
    obtain ⟨t, run⟩ := pureRunning pt.2
    obtain ⟨task, found, phase⟩ := run.user
    have add := log.step d
    cases d <;> try exact List.append_assoc .. ▸ add
    rename_i answers
    have actual := (step_next next).1
    rw [engine_reply_user answers run.current found phase] at actual
    contradiction
  exact (go stop next eff).imp (fun h => ⟨h, after⟩) (fun h => ⟨h, after⟩)

theorem retWithStore {st : Public.Frames} {o : Public.Out} {u}
    (pop : Thread.ret Img.image st o = .next u) (stack : ChatStack st) (k : KernelData) :
    Thread.ret Img.image st {o with store := k} = .next (u.withStore k) := by
  obtain ⟨frames, rfl, framed⟩ := stack
  have atCall {st' : Public.Frames} {f b guard rest} (eqn : st' = Frame.call f b guard :: rest)
      (ret : Thread.ret Img.image st' o = .next u) :
      Thread.ret Img.image st' {o with store := k} = .next (u.withStore k) := by
    subst st'
    simp only [Thread.ret] at ret ⊢
    split at ret
    · rename_i accepts
      rw [ite_eq_left accepts]
      rw [Thread.Outcome.ofOption_eq_next] at ret ⊢
      unfold Thread.enter at ret ⊢
      split at ret
      · cases ret
      · rename_i F fn
        split at ret
        · cases ret
        · rename_i body blocks
          cases ret
          rfl
    · cases ret
  cases frames with
  | nil => exact atCall rfl pop
  | cons fr rest =>
    obtain ⟨f,b,pc,rfl,_,_⟩ := framed fr (by simp)
    exact atCall rfl pop

/-- A concrete pure run into its caller also gives a scoped stdout segment.
    The physical return and reply list refer to this invocation. -/
theorem pureReturn {l ds J visits p x t u n st o} {post : Public.Out → Public.Replies → Prop}
    (pure : PureTransport l ds) (cur : Cursor l ds J visits p x) (run : Running x l.tid t)
    (stack : ChatStack st) (path : StepsN Img.image (n+1) t u) (checked : PurePath l t (n+1))
    (pop : Thread.ret Img.image st o = .next u)
    (result : ∀ k, TimersExpired o.store k → post {o with store := k} []) :
    ScopedChunk .output l ds J visits (fun _ => True) (fun q y => ∃ out rs v,
      NativeReplies l (ds ++ p) (ds ++ q) rs ∧ post out rs ∧ Thread.ret Img.image st out = .next v ∧
      Running y l.tid v ∧ Cursor l ds J visits q y) p x := by
  obtain ⟨live, start, go⟩ := logPure (pure cur run path checked)
  refine ⟨live, start, fun hz => ?_⟩
  obtain ⟨⟨cursor, inspect⟩, step⟩ := go hz
  refine ⟨⟨⟨cursor, inspect.ofPure⟩, trivial⟩, fun stop next eff => ?_⟩
  apply (step stop next eff).imp_right
  rintro ⟨⟨atEnd, running, time⟩, log⟩
  exact ⟨_, [], _, log, result _ (ret_store pop ▸ time), retWithStore pop stack _, running, atEnd⟩

end ProvableZdr.Llama2c.Parts.ChatLoop.NewlineCall
