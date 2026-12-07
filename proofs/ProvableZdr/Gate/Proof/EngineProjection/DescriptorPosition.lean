import ProvableZdr.Gate.Proof.EngineProjection.OpenPosition
import ProvableZdr.Gate.Proof.Machine.Extra.CloseReply

namespace ProvableZdr.Gate.Proof.EngineProjectionCases.FilePosition
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Walk Extra.KernelStop

private theorem tableRows {k : KernelData} (old : ReleaseState k) (tables) :
    ReleaseState {k with fileTables := tables} :=
  ⟨old.bounded,⟨old.free.files,old.free.vms⟩,old.sockets⟩

private theorem checkedRelease {k u : KernelData} {fd es} (old : ReleaseState k)
    (ran : k.releaseOpenFileCheckedE fd = .ok (u,es)) : ReleaseState u :=
  ((privconst% ProvableZdr.Gate.Proof.EngineProjection.ReleasePosition
    ProvableZdr.Gate.Proof.EngineProjectionCases.FilePosition.releaseRules) k).checked fd old _ ran

theorem close {k raw answers cpu r} (old : ReleaseState k)
    (ran : Syscalls.execute k 3 raw answers cpu = .ok r) : ReleaseState r.kernel := by
  have which : catalog.lookup 3 = some (Handler.returning fun a => Syscalls.Files.Close.execute (.decode a)) := rfl
  apply Walk.dispatch_noKvm ReleaseState.free which _ ran
  intro last out body
  obtain ⟨_,inner,_⟩ := Walk.returning_run body
  rcases Files.close_run_selected _ inner with same | ⟨owner,file,events,_,released⟩
  · rw [same]; exact tableRows old _
  · exact checkedRelease (tableRows old _) released

theorem dup2 {k raw answers cpu r} (old : ReleaseState k)
    (ran : Syscalls.execute k 33 raw answers cpu = .ok r) : ReleaseState r.kernel := by
  have which : catalog.lookup 33 = some (Handler.returning fun a => Syscalls.Files.Dup2.execute (.decode a)) := rfl
  apply Walk.dispatch_noKvm ReleaseState.free which _ ran
  intro last out body
  obtain ⟨_,inner,_⟩ := Walk.returning_run body
  rcases Installs.dup2_run _ inner with same | ⟨table,owner,d,_,_,_,inserted | ⟨file,events,released⟩⟩
  · rw [same]; exact tableRows old _
  · rw [inserted]; exact tableRows old _
  · exact checkedRelease (tableRows old _) released

theorem pipe2 {s : KernelState} {tid answers r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid)
    (old : Bounded s.external.openFiles)
    (ran : Syscalls.execute s.external 293 (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    Bounded r.kernel.openFiles := by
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
  intro key f inode hit target
  have base := congrArg KernelData.openFiles (CopyGrowth.kernel_after_growth growth)
  change grown.openFiles = s.external.openFiles at base
  rw [final] at hit
  rcases done with copied | ⟨m,caller,fd1,fd2,f1,f2,flag,copied,_,readEnd,writeEnd,shape⟩
  · have frame := congrArg KernelData.openFiles copied.kernel
    rw [frame.trans base] at hit
    exact old hit target
  · have frame := congrArg KernelData.openFiles copied.kernel
    have source : Bounded m.openFiles := by rw [frame.trans base]; exact fun {_ _ _} row tag => old row tag
    have bound {p : OpenFile} (end_ : p.target = .pipe m.freshPipe) :
        ∀ ino, p.target = .file ino → p.offset ≤ Syscalls.Files.maxFileOffset := by
      intro ino tag; rw [end_] at tag; cases tag
    rw [shape] at hit
    exact install (k := m.installOpenFile caller.fileTable fd1 f1 flag)
      (install source caller.fileTable fd1 f1 flag (bound readEnd)) caller.fileTable fd2 f2 flag (bound writeEnd) hit target

private structure Good (k : KernelData) : Prop where
  bounded : Bounded k.openFiles

theorem socket {s : KernelState} {raw answers r} (mi : MachineInv s)
    (old : Bounded s.external.openFiles)
    (ran : Syscalls.execute s.external 41 raw answers (Engine.cpuInfo P) = .ok r) : Bounded r.kernel.openFiles := by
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
  intro key f inode row target
  rw [eq] at row
  have kept : Good last.kernel := by
    apply Installs.socket_preserves Good _ _ args ⟨old⟩ body
    · intro k table fd h
      exact ⟨h.bounded⟩
    · intro k table fd sockets sid status flag h
      constructor
      intro id g ino row tag
      exact install (k := {k with sockets}) h.bounded table fd _ flag (fun _ bad => by cases bad) row tag
  exact kept.bounded row target

end ProvableZdr.Gate.Proof.EngineProjectionCases.FilePosition
