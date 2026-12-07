import ProvableZdr.Gate.Proof.EngineProjection.Writer
import ProvableZdr.Gate.Proof.Machine.Extra.PipeReply
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.LiveOpen

namespace ProvableZdr.Gate.Proof.EngineProjectionCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Extra.KernelStop

/-- Allocating a fresh description leaves all previous descriptions in place. -/
private theorem install_row {k : KernelData} {id f} (was : k.openFiles.openFiles.get? id = some f)
    (table fd file flag) : (k.installOpenFile table fd file flag).openFiles.openFiles.get? id = some f := by
  rw [openFiles_installOpenFile, ite_eq_right (show id ≠ k.freshOpenFile by
    rintro rfl
    rw [VM.freshOpenFile_get?] at was
    contradiction)]
  exact was

private theorem targets_of_rows {k u : KernelData}
    (rows : ∀ {id f}, k.openFiles.openFiles.get? id = some f → u.openFiles.openFiles.get? id = some f) :
    PipeTargets k u := by
  intro id f g p was pipe now
  cases Option.some.inj ((rows was).symm.trans now)
  exact pipe

private theorem open_effect_row {k rs req id f}
    (choice : Files.Open.Choice k rs req) (was : k.openFiles.openFiles.get? id = some f) :
    (Files.Open.effect k rs req choice).kernel.openFiles.openFiles.get? id = some f := by
  cases choice with
  | openedExisting _ _ _ file md _ _ target next got =>
    obtain rfl := Files.open_target_kernel got
    apply install_row
    show (if _ then _ else _ : KernelData).openFiles.openFiles.get? id = some f
    split
    · rwa [(Sub.HandlerWalks.Live.truncateFile_tables ..).2]
    · exact was
  | created =>
    apply install_row
    exact was
  | failed err why =>
    cases why <;> first | exact was | skip
    case truncation st =>
      cases st <;> first | exact was | skip
      change (k.truncateFileContents _ 0).openFiles.openFiles.get? id = some f
      rwa [(Sub.HandlerWalks.Live.truncateFileContents_tables ..).2]

theorem open_pipeTargets {s : KernelState} {raw answers r} (mi : MachineInv s)
    (ran : Syscalls.execute s.external 2 raw answers (Engine.cpuInfo P) = .ok r) : PipeTargets s.external r.kernel := by
  have which : catalog.lookup 2 = some (Handler.returning fun a => growingStacks (Files.Open.execute (.decode a))) := rfl
  obtain ⟨_, last, space, post, body, _, sweep, eq⟩ := Files.dispatch_return which ran
  change Kvm.releaseUnheld space last = .ok ((), post) at sweep
  rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ (Procs.OpenCall.body_referenced mi body)] at sweep
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj sweep)
  apply targets_of_rows
  intro id f was
  rw [eq]
  let row (k : KernelData) := k.openFiles.openFiles.get? id = some f
  apply Installs.retry_fields (P := row) (Q := row) _ _ was body
  · intro k space addr len perm kind old
    unfold StackGrowth.grow
    split <;> exact old
  · intro ctx last v old inner
    obtain ⟨rs, choice, _, actual, _⟩ := Files.open_run_effect (request := (Files.Open.Arguments.decode raw).toRequest) inner
    exact actual ▸ open_effect_row choice old

theorem pipe2_pipeTargets {s : KernelState} {tid answers r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid)
    (ran : Syscalls.execute s.external 293 (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    PipeTargets s.external r.kernel := by
  have which : catalog.lookup 293 = some (Handler.returning fun raw =>
    growingStacks (Pipe.create raw.arg1 (raw.arg2.setWidth 32))) := rfl
  obtain ⟨_,mid,space,post,acted,_,sweep,final⟩ := Files.dispatch_return which ran
  have kept : ∃ grown, KernelFrame.Grows s.external grown ∧ PipeReply.Done grown call.task.space mid.kernel := by
    apply KernelFrame.stack_retries (Q := fun _ k => ∃ grown, KernelFrame.Grows s.external grown ∧
      PipeReply.Done grown call.task.space k) _ acted
    intro c last _ growth run
    exact ⟨_,growth,PipeReply.pipe_done (ReplyCopy.current_of_growth growth call) _ _ (.refl ..) run⟩
  obtain ⟨grown,growth,done⟩ := kept
  have clean := done.noKvm growth mi.pid1.noKvm
  change Kvm.releaseUnheld space mid = .ok ((),post) at sweep
  rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ clean.allKvmReferenced] at sweep
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj sweep)
  apply targets_of_rows
  intro id f was
  have base := congrArg KernelData.openFiles (CopyGrowth.kernel_after_growth growth)
  change grown.openFiles = s.external.openFiles at base
  rw [final]
  rcases done with copied | ⟨m,caller,fd1,fd2,f1,f2,flag,frame,_,_,_,shape⟩
  · have frame := congrArg KernelData.openFiles copied.kernel
    rwa [frame.trans base]
  · have before : m.openFiles.openFiles.get? id = some f := by
      have copied := congrArg KernelData.openFiles frame.kernel
      rwa [copied.trans base]
    rw [shape]
    exact install_row (install_row before _ _ _ _) _ _ _ _

theorem socket_pipeTargets {s : KernelState} {raw answers r} (mi : MachineInv s)
    (ran : Syscalls.execute s.external 41 raw answers (Engine.cpuInfo P) = .ok r) : PipeTargets s.external r.kernel := by
  let args := Socket.Create.Arguments.decode raw
  obtain ⟨_,last,space,post,body,_,sweep,eq⟩ := Files.dispatch_return
    (body := fun a => Socket.Create.execute (.decode a)) rfl ran
  have clean : VM.NoKvm last.kernel := by
    apply Installs.socket_preserves VM.NoKvm _ _ args mi.pid1.noKvm body
    · intro k table fd old
      exact ⟨old.files, old.vms⟩
    · intro k table fd sockets id status flag old
      refine ⟨?_,old.vms⟩
      intro n file hit driver
      rw [openFiles_installOpenFile] at hit
      split at hit
      · cases hit; intro bad; cases bad
      · exact old.files _ _ hit driver
  change Kvm.releaseUnheld space last = .ok ((),post) at sweep
  rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ clean.allKvmReferenced] at sweep
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj sweep)
  apply targets_of_rows
  intro id f was
  rw [eq]
  apply Installs.socket_preserves (fun k => k.openFiles.openFiles.get? id = some f) _ _ args was body
  · intro k table fd old
    exact old
  · intro k table fd sockets sid status flag old
    exact install_row (k := {k with sockets}) old _ _ _ _

end ProvableZdr.Gate.Proof.EngineProjectionCases
