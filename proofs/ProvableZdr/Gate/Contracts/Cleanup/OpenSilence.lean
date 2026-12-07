import ProvableZdr.Gate.Contracts.Cleanup.OpenEvents
import ProvableZdr.Gate.Contracts.Cleanup.OpenDispatch
import ProvableZdr.Gate.Contracts.Cleanup.ReturnValue

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs

local macro "bindOk" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `ProvableZdr.Gate.Proof.Files.OpenExecution `ProvableZdr.Gate.Proof.Files.bind_ok))

private theorem dispatch_events {k nr raw answers cpu result body}
    (which : catalog.lookup nr = some (Handler.returning body))
    (done : Syscalls.execute k nr raw answers cpu = .ok result) :
    ∃ v last space post, (body raw).run ⟨k,answers,[],none,cpu⟩ = .ok (v,last) ∧
      result.outcome = .returns v ∧ (Driver.releaseUnheld space).run last = .ok ((),post) ∧
      result.events = post.events := by
  unfold Syscalls.execute at done
  rw [which] at done
  unfold runOutcome at done
  dsimp only [bind,Except.bind] at done
  split at done <;> try contradiction
  rename_i returned eq
  obtain ⟨out,ctx⟩ := returned
  split at done <;> try contradiction
  cases done
  unfold withDriverReleaseOnReturn Handler.returning at eq
  obtain ⟨middle,mid,bodyRan,rest⟩ := bindOk eq
  rw [StateT.run_map] at bodyRan
  cases handler : (body raw).run ⟨k,answers,[],none,cpu⟩ with
  | error stop => rw [handler] at bodyRan; contradiction
  | ok pair =>
    obtain ⟨v,last⟩ := pair
    rw [handler] at bodyRan
    cases bodyRan
    obtain ⟨task,pre,taskRan,releaseThen⟩ := bindOk rest
    unfold getCurrentTask at taskRan
    simp only [StateT.run_bind,StateT.run_get,pure_bind] at taskRan
    split at taskRan <;> try contradiction
    cases taskRan
    obtain ⟨⟨⟩,post,actual,h⟩ := bindOk releaseThen
    cases h
    exact ⟨v,last,_,_,rfl,rfl,actual,rfl⟩


private theorem direct_events {ctx last : Context} {v}
    (path : (checkUserString truncateRequest.pathAddress pathMax).run ctx = .ok ((),ctx))
    (ran : truncateRequest.execute.run ctx = .ok (v,last)) : last.events = ctx.events := by
  simp only [Open.Request.execute,StateT.run_bind,StateT.run_get,pure_bind] at ran
  cases resources : Open.Resources.read.run ctx with
  | error stop => rw [resources] at ran; contradiction
  | ok pair =>
    obtain ⟨r,mid⟩ := pair
    have eq := (Files.open_resources_of_ok resources).1
    subst mid
    rw [resources] at ran
    dsimp only [bind,Except.bind] at ran
    have flags : (truncateRequest.flagsValid && !truncateRequest.hasUnmodeledFlags) = true := by decide
    simp only [flags,ite_true,StateT.run,StateT.bind] at ran
    change checkUserString truncateRequest.pathAddress pathMax ctx = .ok ((),ctx) at path
    rw [path] at ran
    dsimp only [bind,Except.bind] at ran
    cases read : (Open.Choice.read ctx.kernel r truncateRequest).run ctx with
    | error err =>
      change Open.Choice.read ctx.kernel r truncateRequest ctx = .error err at read
      rw [read] at ran; contradiction
    | ok pair =>
      obtain ⟨choice,next⟩ := pair
      have same := OpenEvents.choice_events read
      change Open.Choice.read ctx.kernel r truncateRequest ctx = .ok (choice,next) at read
      rw [read] at ran
      cases ran
      exact same

/-- The measured open contributes no events, through the actual dispatch, driver
release, signal check and rseq return. -/
theorem truncate_reply_events {h s w u answers es c value last} (inv : Invariant installed h s w)
    (step : Engine.step P s (.reply answers) = .next u es)
    (seen : (Edge.mk s (.reply answers) u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 2)
    (request : (Open.Arguments.decode c.args).toRequest = truncateRequest)
    (direct : truncateRequest.execute.run ⟨s.external,answers,[],some [],Engine.cpuInfo P⟩ = .ok (value,last)) :
    es = [] := by
  have current : s.external.current = some pid1 := (Files.actor_of_call seen).trans (congrArg some pid)
  obtain ⟨t,task,_⟩ := inv.endpoint.pid1Process.task
  have active : s.external.currentTask? = some t := by simp [KernelData.currentTask?,current,task]
  obtain ⟨_,_,_,sp,_,vm,_⟩ := inv.endpoint.refined.machine.images.source
  have ordinary := direct_events (Files.check_create_path inv.endpoint.refined.machine.images rfl active
    (inv.endpoint.refined.machine.images.taskSpace t task) vm) direct
  obtain ⟨res,dispatch,complete⟩ := Files.pid1_dispatch inv.endpoint.pid1Process step seen pid
  rw [nr] at dispatch
  have which : catalog.lookup 2 = some (Handler.returning fun raw =>
    growingStacks (Open.execute (Open.Arguments.decode raw))) := rfl
  obtain ⟨v,next,_,post,ran,out,sweep,emitted⟩ := dispatch_events which dispatch
  change (growingStacks (Open.Arguments.decode c.args).toRequest.execute).run _ = _ at ran
  have grow : (growingStacks truncateRequest.execute).run ⟨s.external,answers,[],none,Engine.cpuInfo P⟩ =
      .ok (value,{last with failedGrowths := none}) := by
    unfold growingStacks
    dsimp only [StateT.run]
    conv => lhs; whnf
    rw [direct]
  rw [request,grow] at ran
  have eq := congrArg (fun p : BitVec 64 × Context => p.2.events) (Except.ok.inj ran)
  have tables := (Files.open_dispatch_tables dispatch).1
  have returned := (completed_reply_value out (fun _ got => inv.endpoint.pid1Quiet.not_pending
    (by simpa only [KernelData.task?,tables] using got)) complete).2.2.1
  exact returned.trans (emitted.trans ((OpenEvents.driver_events sweep).trans (eq.symm.trans ordinary)))

end ProvableZdr.Gate.Proof.Cleanup
