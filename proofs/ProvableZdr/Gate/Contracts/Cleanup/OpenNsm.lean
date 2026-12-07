import ProvableZdr.Gate.Contracts.Cleanup.ReturnValue
import ProvableZdr.Gate.Proof.Files.OpenTables

namespace ProvableZdr.Gate.Proof.Cleanup.OpenLog
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs

private def logOf (k : KernelData) := (k.drivers.nsmRequests,replyProcessView k pid1)

private theorem fill (k : KernelData) (file indices) : logOf (k.fillHoles file indices) = logOf k := by
  unfold KernelData.fillHoles
  apply List.foldlRecOn (motive := fun u => logOf u = logOf k) _ _ rfl
  intro u ih _ _
  repeat' first | exact ih | split

private theorem sync (k : KernelData) (file) : logOf (k.syncFile file) = logOf k := by
  unfold KernelData.syncFile
  dsimp only
  split <;> try rfl
  split <;> exact fill k file _

private theorem contents (k : KernelData) (file sz) :
    logOf (k.truncateFileContents file sz) = logOf k := by
  unfold KernelData.truncateFileContents
  split <;> first | rfl | exact sync _ file

private theorem trunc (k : KernelData) (file sz c) : logOf (k.truncateFile file sz c) = logOf k := by
  unfold KernelData.truncateFile
  split <;> first | rfl | exact contents k file sz

local macro "openSource" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `ProvableZdr.Gate.Proof.Files.OpenReferences `ProvableZdr.Gate.Proof.Files.opened_source))

private theorem effect {k rs req} (choice : Open.Choice k rs req) :
    logOf (Open.effect k rs req choice).kernel = logOf k := by
  cases choice with
  | openedExisting _ _ _ file md _ _ target next got =>
    obtain ⟨rfl,_⟩ := openSource got
    simp only [Open.effect]
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.truncateOnOpen))))
    split <;> first | rfl | exact trunc next file 0 rs.credentials
  | created => rfl
  | failed err why =>
    cases why <;> try rfl
    case truncation st => cases st <;> first | rfl | exact contents k _ 0

private theorem retry {α} (body : SysM α)
    (preserves : ∀ {ctx next v}, body.run ctx = .ok (v,next) → logOf next.kernel = logOf ctx.kernel)
    {ctx next v} (ran : (growingStacks body).run ctx = .ok (v,next)) :
    logOf next.kernel = logOf ctx.kernel := by
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  generalize fuelEq : ctx.answers.length + 1 = fuel at ran
  generalize stateEq : ctx.kernel = state at ran ⊢
  generalize answersEq : ctx.answers = answers at ran
  clear fuelEq stateEq answersEq
  induction fuel generalizing state answers with
  | zero => contradiction
  | succ fuel ih =>
    conv at ran => lhs; whnf
    split at ran
    · dsimp only at ran
      split at ran
      · rename_i stack found
        have recurred := ih _ _ ran
        unfold StackGrowth.grow at recurred
        split at recurred <;> exact recurred
      · contradiction
    · rename_i value mid ok
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      exact preserves ok
    · contradiction

private theorem consume (k : KernelData) (id : OpenFileId) :
    logOf (k.consumeEventfdCounter id).2 = logOf k := by
  unfold KernelData.consumeEventfdCounter
  repeat first | rfl | split

private theorem irq (k : KernelData) (vm : KvmVmId) : logOf (k.releaseKvmVmIrqfds vm) = logOf k := by
  unfold KernelData.releaseKvmVmIrqfds
  split
  · rfl
  · apply List.foldlRecOn (motive := fun u => logOf u = logOf k) _ _ rfl
    intro u before reg _
    dsimp only
    split <;> exact (consume u reg.openFileId).trans before

private theorem release (k : KernelData) (space : AddressSpaceId) («slots» : KvmVmId → Bool) :
    logOf (k.releaseKvm space «slots») = logOf k := by
  have files : logOf k.releaseKvmFiles = logOf k := by
    unfold KernelData.releaseKvmFiles
    apply List.foldlRecOn (motive := fun u => logOf u = logOf k) _ _ rfl
    rintro u prior ⟨id,f⟩ _
    dsimp only
    repeat first | exact prior | exact (irq u _).trans prior | split
  unfold KernelData.releaseKvm
  apply List.foldlRecOn (motive := fun u => logOf u = logOf k) _ _ files
  rintro u prior ⟨id,vm⟩ _
  dsimp only
  split
  · exact prior
  · unfold KernelData.destroyKvmVm
    split <;> first | exact prior | split <;> exact prior

private theorem driver_logOf {ctx last : Context} {space : AddressSpaceId}
    (ran : (Driver.releaseUnheld space).run ctx = .ok ((),last)) :
    logOf last.kernel = logOf ctx.kernel := by
  unfold Driver.releaseUnheld Kvm.releaseUnheld at ran
  simp only [StateT.run_bind,StateT.run_get,pure_bind] at ran
  simp only [bind,Except.bind] at ran
  split at ran
  · contradiction
  · rename_i pair parsed
    cases ran
    exact release ctx.kernel space (fun id => !pair.1.contains id)

/-- No accepted PID-1 open can add a request to the NSM log, including
through growing-stack retries, driver release and the return to user mode. -/
theorem open_reply_view {h s w u answers es call} (inv : Invariant installed h s w)
    (step : Engine.step P s (.reply answers) = .next u es)
    (seen : (Edge.mk s (.reply answers) u es).call = some call) (pid : call.tid = pid1) (nr : call.nr = 2) :
    u.external.drivers.nsmRequests = s.external.drivers.nsmRequests ∧ replyProcessView u.external pid1 = replyProcessView s.external pid1 := by
  obtain ⟨res,dispatch,complete⟩ := Files.pid1_dispatch inv.endpoint.pid1Process step seen pid
  rw [nr] at dispatch
  have which : catalog.lookup 2 = some (Handler.returning fun raw =>
    growingStacks (Open.execute (Open.Arguments.decode raw))) := rfl
  obtain ⟨value,last,_,_,ran,out,sweep,result⟩ := Files.dispatch_return which dispatch
  have handler : logOf last.kernel = logOf s.external := retry _ (fun ok => by
    obtain ⟨_,choice,_,next,_⟩ := Files.open_run_effect ok
    rw [next]; exact effect choice) ran
  have tasks := (Files.open_dispatch_tables dispatch).1
  have finished := (completed_reply_view out (fun _ got =>
    inv.endpoint.pid1Quiet.not_pending (by simpa only [KernelData.task?,tasks] using got)) complete).2.2.2
  obtain ⟨nsm,fields⟩ := finished
  have changed : logOf res.kernel = logOf s.external := result ▸ (driver_logOf sweep).trans handler
  exact ⟨nsm.trans (congrArg Prod.fst changed),fields.trans (congrArg Prod.snd changed)⟩

theorem open_reply_nsm {h s w u answers es call} (inv : Invariant installed h s w)
    (step : Engine.step P s (.reply answers) = .next u es)
    (seen : (Edge.mk s (.reply answers) u es).call = some call) (pid : call.tid = pid1) (nr : call.nr = 2) :
    u.external.drivers.nsmRequests = s.external.drivers.nsmRequests :=
  (open_reply_view inv step seen pid nr).1

end ProvableZdr.Gate.Proof.Cleanup.OpenLog
