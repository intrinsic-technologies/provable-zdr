import ProvableZdr.Gate.Proof.Sub.HandlerWalks.Resume
import ProvableZdr.Gate.Contracts.Reply.QuietKernel

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Contracts

/-- The scalar read and child wait bodies can only return a value or block. -/
private def ReturnsOrBlocks (op : SysM Syscalls.Outcome) : Prop :=
  ∀ {ctx last : Context} {out}, op.run ctx = .ok (out,last) → Sink.ReturnedOrBlocked out

private theorem ReturnsOrBlocks.bind {α : Type} (before : SysM α) {tail : α → SysM Syscalls.Outcome}
    (keep : ∀ a, ReturnsOrBlocks (tail a)) : ReturnsOrBlocks (before >>= tail) := by
  intro ctx last out ran
  obtain ⟨a,mid,_,rest⟩ := Attempt.run_bind_ok ran
  exact keep a rest

private theorem ReturnsOrBlocks.block (w : Wait) : ReturnsOrBlocks (Syscalls.block w) := by
  intro ctx last out ran
  exact .inr (Attempt.block_run_frame ran).1

private theorem ReturnsOrBlocks.ret (v : BitVec 64) : ReturnsOrBlocks (pure (.returns v)) := by
  intro ctx last out ran
  cases ran
  exact .inl ⟨v,rfl⟩

private theorem ReturnsOrBlocks.stop (err : Stop) : ReturnsOrBlocks (throw err) := by
  intro ctx last out ran
  cases ran

private theorem ReturnsOrBlocks.stopBind {α : Type} (err : Stop) (f : α → SysM Syscalls.Outcome) :
    ReturnsOrBlocks (throw err >>= f) := by
  rintro ctx last out ⟨⟩

local macro "outcome_step" : tactic => `(tactic| first
  | with_reducible apply ReturnsOrBlocks.ret
  | with_reducible apply ReturnsOrBlocks.stopBind
  | with_reducible apply ReturnsOrBlocks.stop
  | with_reducible apply ReturnsOrBlocks.block
  | with_reducible refine ReturnsOrBlocks.bind _ (fun _ => ?_)
  | dsimp only
  | split)

theorem wait_resume_shape (target : WaitTarget) (addr usage : BitVec 64) {ctx mid : Context} {out}
    (ran : (Wait4.resume target addr usage).run ctx = .ok (out,mid)) : Sink.ReturnedOrBlocked out := by
  suffices h : ReturnsOrBlocks (Wait4.resume target addr usage) from h ran
  unfold Wait4.resume
  rw [Attempt.doWait_def]
  repeat' outcome_step

theorem pipe_resume_shape (file buffers count) {ctx mid : Context} {out}
    (ran : (Pipe.resumeRead file buffers count).run ctx = .ok (out,mid)) : Sink.ReturnedOrBlocked out := by
  have pass (opened id first) : ReturnsOrBlocks
      ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass) file opened id buffers count first) := by
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readPass))))
    repeat' outcome_step
  suffices h : ReturnsOrBlocks (Pipe.resumeRead file buffers count) from h ran
  unfold Pipe.resumeRead
  repeat' first | with_reducible apply pass | outcome_step

private theorem recorded_nsm {wait entry k o u} (record : Resume.Recorded wait entry k o u) :
    u.drivers.nsmRequests = k.drivers.nsmRequests := by cases record <;> rfl

/-- The child wait has no open file to release, including when reblocking or reporting a wait
error. Its copy-out and optional driver sweep both leave the observation channels unchanged. -/
theorem child_retry_quiet {h s w answers u es t entry target addr usage}
    (inv : Invariant installed h s w) (found : s.external.task? pid1 = some t)
    (phase : t.phase = .blocked entry (.child target addr usage))
    (step : Engine.step P s (.resume pid1 answers) = .next u es) :
    es = [] ∧ u.external.drivers.nsmRequests = s.external.drivers.nsmRequests := by
  obtain ⟨r,run,_⟩ := Attempt.resume_step_run step
  obtain ⟨post,events⟩ := Reply.accepted_resume run step
  obtain ⟨start,mid,v,grew,empty,took,ev,log,_⟩ := resume_envelope run
  have before := grew.quiet
  have row : start.kernel.task? pid1 = some t := by simpa only [KernelData.task?,before.tasks] using found
  have off := pid1_resume_off_cpu found phase step
  have trace := regular_trace row phase (before.current ▸ off) (inv.endpoint.pid1Quiet.not_pending found)
    (op := Wait4.resume target addr usage) rfl trivial (fun ran => wait_resume_shape _ _ _ ran) took
  obtain ⟨kernel,first,body,record,release,last⟩ := trace
  obtain ⟨releaseKernel,releaseEvents⟩ := Prod.mk.inj (Except.ok.inj release)
  have output := Reply.wait_resume_events target addr usage body
  have nsm := Nsm.waitBody target addr usage false body
  have initial : start.kernel.drivers.nsmRequests = s.external.drivers.nsmRequests :=
    grew.induct_state (A := fun k => k.drivers.nsmRequests = s.external.drivers.nsmRequests) rfl (by
      intro k id n count reg hit old; unfold StackGrowth.grow; split <;> exact old)
  refine ⟨?_,?_⟩
  · have silent : ∀ k : KernelData, KernelData.releaseOutputs k k = [] :=
      fun _ => KernelData.releaseOutputs_of_sockets rfl
    rw [events,ev,last,← releaseEvents,silent,List.append_nil,output,first,empty]
  · rw [post,log,← releaseKernel]
    exact (recorded_nsm record).trans (nsm.trans ((congrArg (fun k : KernelData => k.drivers.nsmRequests) kernel).trans initial))

end ProvableZdr.Gate.Proof.Sub.HandlerWalks
