import ProvableZdr.Gate.Proof.Files.CreatePath
import ProvableZdr.Gate.Proof.Files.OpenPacket
import ProvableZdr.Gate.Proof.Files.OpenTables

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files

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
    createRequest.execute.run ctx ≠ .error (.input (.grewStack sid start count remaining)) := by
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
    have test : (createRequest.flagsValid && !createRequest.hasUnmodeledFlags) = true := by decide
    simp only [test,ite_true] at err
    have path := check_create_path layout kernel active space vm
    change (checkUserString createRequest.pathAddress pathMax).run ctx = _ at path
    simp only [StateT.run,StateT.bind] at err
    change checkUserString createRequest.pathAddress pathMax ctx = .ok ((),ctx) at path
    rw [path] at err
    dsimp only [bind,Except.bind] at err
    cases choice : (Open.Choice.read ctx.kernel rs createRequest).run ctx with
    | error stop =>
      change Open.Choice.read ctx.kernel rs createRequest ctx = .error stop at choice
      rw [choice] at err; cases err
      exact open_choice_no_growth _ _ _ _ _ _ _ _ choice
    | ok next =>
      change Open.Choice.read ctx.kernel rs createRequest ctx = .ok next at choice
      rw [choice] at err; cases next; contradiction

theorem body_at_first_attempt {α : Type} (body : SysM α)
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

/-- Invert the catalog's nr-2 dispatch at the measured pathname. No stack
retry intervenes, so the choice, filesystem context and credentials belong
to the original caller and address space, even for a late open failure. -/
theorem create_dispatch_tables {h s} (layout : Control.ImageLayout h s) {t sp}
    (noKvm : LinuxUserProofs.VM.NoKvm s.external)
    (active : s.external.currentTask? = some t) (space : t.space = ⟨0⟩)
    (vm : s.external.space? ⟨0⟩ = some sp) {raw : RawArguments}
    (ptr : raw.arg1 = 0x4070ef) (flags : raw.arg2 = 0x800c1) (mode : raw.arg3 = 0o444)
    {answers cpu result} (done : Syscalls.execute s.external 2 raw answers cpu = .ok result) :
    ∃ (rs : Open.Resources) (choice : Open.Choice s.external rs createRequest),
      rs.fileTableId = t.fileTable ∧ s.external.currentFileTable? = some rs.fileTable ∧
      rs.space = sp ∧ rs.credentials = t.credentials ∧ s.external.currentFsContext? = some rs.fsContext ∧
      result.kernel = (Open.effect s.external rs createRequest choice).kernel ∧
      result.outcome = .returns (Open.effect s.external rs createRequest choice).value := by
  have which : catalog.lookup 2 = some (Handler.returning fun raw =>
      growingStacks (Open.execute (Open.Arguments.decode raw))) := rfl
  obtain ⟨value,last,fd,post,ran,out,sweep,endState⟩ := dispatch_return which done
  have req : (Open.Arguments.decode raw).toRequest = createRequest := by
    simp only [Open.Arguments.decode,ptr,flags,mode]; rfl
  change (growingStacks (Open.Arguments.decode raw).toRequest.execute).run _ = _ at ran
  rw [req] at ran
  obtain ⟨after,body,same⟩ := body_at_first_attempt _ (request_no_growth layout rfl active space vm) ran
  obtain ⟨rs,choice,⟨before,resource⟩,effect,valueEq⟩ := open_run_effect body
  obtain ⟨_,caller,found,creds,tableId,selected,table,fs⟩ := open_resources_of_ok resource
  change s.external.currentTask? = some caller at found
  cases Option.some.inj (active.symm.trans found)
  change s.external.currentSpace? = some rs.space at selected
  have cur : s.external.currentSpace? = some sp := by simp [KernelData.currentSpace?,active,space,vm]
  have noDriver : LinuxUserProofs.VM.NoKvm last.kernel := by
    rw [← same,effect]
    exact create_choice_no_kvm noKvm rs choice
  have preserved : (Driver.releaseUnheld fd).run last = .ok ((),last) :=
    LinuxUserProofs.VM.releaseUnheld_run_of_allKvmReferenced fd last noDriver.allKvmReferenced
  rw [preserved] at sweep
  cases sweep
  exact ⟨rs,choice,tableId,table,Option.some.inj (selected.symm.trans cur),creds,fs,
    endState.trans (same.symm.trans effect),out.trans (congrArg Outcome.returns valueEq)⟩

theorem create_dispatch {h s} (layout : Control.ImageLayout h s) {t sp}
    (noKvm : LinuxUserProofs.VM.NoKvm s.external)
    (active : s.external.currentTask? = some t) (space : t.space = ⟨0⟩)
    (vm : s.external.space? ⟨0⟩ = some sp) {raw : RawArguments}
    (ptr : raw.arg1 = 0x4070ef) (flags : raw.arg2 = 0x800c1) (mode : raw.arg3 = 0o444)
    {answers cpu result} (done : Syscalls.execute s.external 2 raw answers cpu = .ok result) :
    ∃ (rs : Open.Resources) (choice : Open.Choice s.external rs createRequest),
      rs.space = sp ∧ rs.credentials = t.credentials ∧ s.external.currentFsContext? = some rs.fsContext ∧
      result.kernel = (Open.effect s.external rs createRequest choice).kernel ∧
      result.outcome = .returns (Open.effect s.external rs createRequest choice).value := by
  obtain ⟨rs,choice,_,_,rest⟩ := create_dispatch_tables layout noKvm active space vm ptr flags mode done
  exact ⟨rs,choice,rest⟩

end ProvableZdr.Gate.Proof.Files
