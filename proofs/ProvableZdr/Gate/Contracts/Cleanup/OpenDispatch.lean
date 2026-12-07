import ProvableZdr.Gate.Contracts.Cleanup.OpenOutcome
import ProvableZdr.Gate.Proof.Files.CreatePath
import ProvableZdr.Gate.Proof.Files.OpenPacket

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files
open ProvableZdr.Gate.Proof.Files

private theorem fact_no_growth {α : Type} (fact : MissingFact) : NoGrowth (throw fact.stop : SysM α) := by
  intro ctx sid start count rest h
  cases fact <;> cases h

private theorem resources_no_growth : NoGrowth Open.Resources.read := by
  unfold Open.Resources.read getCurrentTask getProcess getAddressSpace getFileTable getFsContext
    Recorded.require liftRequire
  repeat' first
    | apply fact_no_growth
    | exact NoGrowth.get
    | apply NoGrowth.pure
    | apply NoGrowth.invariant
    | apply NoGrowth.gap
    | (intro ctx sid start count rest h; cases h)
    | refine NoGrowth.bind ?_ (fun _ => ?_)
    | (split)

private theorem request_no_growth {h s} (layout : Control.ImageLayout h s) {ctx : Context}
    (kernel : ctx.kernel = s.external) {t sp} (active : s.external.currentTask? = some t)
    (space : t.space = ⟨0⟩) (vm : s.external.space? ⟨0⟩ = some sp) (sid start count remaining) :
    truncateRequest.execute.run ctx ≠ .error (.input (.grewStack sid start count remaining)) := by
  intro err
  simp only [Open.Request.execute,StateT.run_bind,StateT.run_get,pure_bind] at err
  cases res : Open.Resources.read.run ctx with
  | error stop =>
    rw [res] at err; cases err
    exact resources_no_growth _ _ _ _ _ res
  | ok pair =>
    obtain ⟨rs,mid⟩ := pair
    have original := (open_resources_of_ok res).1
    subst mid
    rw [res] at err
    dsimp only [bind,Except.bind] at err
    have test : (truncateRequest.flagsValid && !truncateRequest.hasUnmodeledFlags) = true := by decide
    simp only [test,ite_true] at err
    have path := Files.check_create_path layout kernel active space vm
    change (checkUserString truncateRequest.pathAddress pathMax).run ctx = _ at path
    simp only [StateT.run,StateT.bind] at err
    change checkUserString truncateRequest.pathAddress pathMax ctx = .ok ((),ctx) at path
    rw [path] at err
    dsimp only [bind,Except.bind] at err
    cases choice : (Open.Choice.read ctx.kernel rs truncateRequest).run ctx with
    | error stop =>
      change Open.Choice.read ctx.kernel rs truncateRequest ctx = .error stop at choice
      rw [choice] at err; cases err
      exact open_choice_no_growth _ _ _ _ _ _ _ _ choice
    | ok next =>
      change Open.Choice.read ctx.kernel rs truncateRequest ctx = .ok next at choice
      rw [choice] at err; cases next; contradiction

private theorem body_at_first_attempt {α : Type} (body : SysM α)
    {k answers cpu value last}
    (clear : ∀ sid start count remaining,
      body.run ⟨k,answers,[],some [],cpu⟩ ≠ .error (.input (.grewStack sid start count remaining)))
    (ran : (growingStacks body).run ⟨k,answers,[],none,cpu⟩ = .ok (value,last)) :
    ∃ next, body.run ⟨k,answers,[],some [],cpu⟩ = .ok (value,next) ∧ next.kernel = last.kernel := by
  unfold growingStacks at ran
  conv at ran => lhs; whnf
  split at ran
  · rename_i sid start count remaining grow
    exact (clear sid start count remaining grow).elim
  · rename_i v next bodyRan
    cases ran; exact ⟨next,bodyRan,rfl⟩
  · contradiction

/-- Invert an accepted syscall reply at the measured rodata pathname. The open
choice cannot request stack growth, so its source is the initial kernel. -/
theorem truncate_dispatch_first_attempt {h s w u answers es call} (inv : Invariant installed h s w)
    (step : Engine.step P s (.reply answers) = .next u es)
    (seen : (Edge.mk s (.reply answers) u es).call = some call) (pid : call.tid = pid1) (nr : call.nr = 2)
    (request : (Open.Arguments.decode call.args).toRequest = truncateRequest) :
    ∃ res value last, Syscalls.execute s.external 2 call.args answers (Engine.cpuInfo P) = .ok res ∧
      res.outcome = .returns value ∧
      truncateRequest.execute.run ⟨s.external,answers,[],some [],Engine.cpuInfo P⟩ = .ok (value,last) := by
  obtain ⟨res,dispatch,_⟩ := Files.pid1_dispatch inv.endpoint.pid1Process step seen pid
  rw [nr] at dispatch
  have which : catalog.lookup 2 = some (Handler.returning fun raw =>
    growingStacks (Open.execute (Open.Arguments.decode raw))) := rfl
  obtain ⟨v,last,_,_,ran,out,_,_⟩ := Files.dispatch_return which dispatch
  change (growingStacks (Open.Arguments.decode call.args).toRequest.execute).run _ = _ at ran
  rw [request] at ran
  have current := (Files.actor_of_call seen).trans (congrArg some pid)
  change s.external.current = some pid1 at current
  obtain ⟨t,task,_⟩ := inv.endpoint.pid1Process.task
  have active : s.external.currentTask? = some t := by simp [KernelData.currentTask?,current,task]
  obtain ⟨_,_,_,sp,_,vm,_⟩ := inv.endpoint.refined.machine.images.source
  obtain ⟨direct,body,_⟩ := body_at_first_attempt _
    (request_no_growth inv.endpoint.refined.machine.images rfl active
      (inv.endpoint.refined.machine.images.taskSpace t task) vm) ran
  exact ⟨res,v,direct,dispatch,out,body⟩

end ProvableZdr.Gate.Proof.Cleanup
