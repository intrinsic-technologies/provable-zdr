import ProvableZdr.Llama2c.Musl.Stdio.Interior
import ProvableZdr.Mallocng.ScratchDepth.Interior.CompletePrefix

/-! # Replies inside a ranked library call

At a reply step inside a library call tracked by `ScopedRank`, the reply
belongs to the trace of a completed run of the callee's contract, and it
does not raise the number of armed timers. Per-call obligations use the first
fact to classify the pending syscall through the contract's `post`.
-/

namespace ProvableZdr.Llama2c.ReadCheckpoint.CheckpointCallTrace

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.CallLegs
open ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c.Musl.Stdio.Interior
open ProvableZdr.Mallocng.ScratchDepth.Interior

private theorem callsObserved_replyHistory (rs : List (KernelState × Decision)) :
    callsObserved ReplyHistory rs = rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simpa only [callsObserved, List.flatMap_cons, ReplyHistory, List.singleton_append] using
      congrArg (List.cons r) ih

/-- An accepted reply inside a ranked call comes from a pending syscall: the
    rank is `pending`, the successor runs the callee alone, and the call's
    remaining steps continue from it. -/
theorem rankReply {l : Launch} {S : CallsSpec false} {c : S.Ctx}
    {stack : List (Frame KernelData)} {n : Nat} {acc : List (KernelState × Decision)}
    {y z : State image} {a : List Syscalls.Answer}
    (rank : ScopedRank l S c stack n acc y)
    (go : (linuxUserVM image instrs.knows).step y (.reply a) = .next z []) :
    ∃ m u, Running z l.tid u ∧ OnlyTask z.machine l.tid ∧ Agrees instrs.lifting z ∧
      armedCount z.machine.external ≤ armedCount y.machine.external ∧
      CallSteps instrs.lifting l.tid ReplyHistory ExpiryKeeps (NativeEnd l instrs S c stack) m
        (acc ++ ReplyHistory y.machine (.reply a)) u := by
  cases rank with
  | running ag run alone suffix =>
    obtain ⟨task, found, user⟩ := run.user
    rw [vm_reject (engine_reply_user a run.current found user)] at go
    cases go
  | pending keep call every tail =>
    rcases (every _ _ _ call).every a with reject | ⟨z', u, go', run, solo, armed, _⟩
    · rw [reject] at go; cases go
    rw [go] at go'
    cases go'
    exact ⟨_, u, run, solo, call.agrees.of_step instrs.runRule go, armed,
      tail _ _ _ a z u call go run⟩

/-- Accepted replies inside a ranked call never arm a timer. -/
theorem rankReplyArmed {l : Launch} {S : CallsSpec false} {c : S.Ctx}
    {stack : List (Frame KernelData)} {n : Nat} {acc : List (KernelState × Decision)}
    {y z : State image} {a : List Syscalls.Answer}
    (rank : ScopedRank l S c stack n acc y)
    (go : (linuxUserVM image instrs.knows).step y (.reply a) = .next z []) :
    armedCount z.machine.external ≤ armedCount y.machine.external := by
  obtain ⟨_, _, _, _, _, armed, _⟩ := rankReply rank go
  exact armed

/-- An accepted reply inside a ranked call is recorded in the reply trace of
    some completed run of the contract. -/
theorem rankReplyPost {l : Launch} {S : CallsSpec false} {c : S.Ctx}
    {stack : List (Frame KernelData)} {n : Nat} {acc : List (KernelState × Decision)}
    {y z : State image} {a : List Syscalls.Answer}
    (noExit : ∀ u rs, ¬ S.exit c l.tid u rs)
    (rank : ScopedRank l S c stack n acc y)
    (go : (linuxUserVM image instrs.knows).step y (.reply a) = .next z []) :
    ∃ o rs, S.post c o rs ∧ (y.machine, Decision.reply a) ∈ rs := by
  obtain ⟨_, u, run, solo, ag, _, steps⟩ := rankReply rank go
  obtain ⟨suffix, final, endpoint⟩ := complete_prefix steps ag run solo
  rcases endpoint with ⟨_, o, rs, _, _, _, _, post, history⟩ | ⟨_, rs, exit, _⟩
  · refine ⟨o, rs, post, ?_⟩
    rw [List.nil_append, callsObserved_replyHistory] at history
    rw [← history]
    simp [ReplyHistory]
  · exact (noExit _ rs exit).elim

end ProvableZdr.Llama2c.ReadCheckpoint.CheckpointCallTrace
