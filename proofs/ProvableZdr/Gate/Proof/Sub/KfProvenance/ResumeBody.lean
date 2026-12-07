import ProvableZdr.Gate.Proof.Sub.KfProvenance.StatusRead
import ProvableZdr.Gate.Contracts.Wire.QueueTables
import ProvableZdr.Gate.Contracts.Sink.Close
import ProvableZdr.Gate.Contracts.Sink.Read
import ProvableZdr.Gate.LinuxLemmas.Close
import LinuxUserProofs.VM.Close

namespace ProvableZdr.Gate.Proof.Sub.KfProvenance
open LinuxUser LinuxUser.Syscalls LinuxUserProofs

set_option quotPrecheck false
local notation "GetPipe" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.getPipe
local notation "PipeOf" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf
local notation "Pass" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass

private theorem ok_bind {α β : Type} (x : α) (f : α → Except Stop β) :
    (Except.ok x >>= f) = f x := rfl

private theorem held_pipe {ctx : Context} {fd file id}
    (held : ctx.kernel.openFiles.openFiles.get? fd = some file) (target : file.target = .pipe id) :
    (GetPipe fd).run ctx = .ok ((file,id), ctx) := by
  change ((do let some f := (← get).kernel.openFiles.openFiles.get? fd | throw .heldOpenFileMissing
              match f.target.testPipe with
              | .is n => return (f,n)
              | .isNot | .unknown => throw (.invariant "the open description a blocked pipe call waits on is not a pipe")
            : SysM (OpenFile × PipeId)).run ctx) = _
  simp only [StateT.run_bind, StateT.run_get, pure_bind, held, target]
  rfl

private theorem pipe_found (ctx : Context) {id q} (found : ctx.kernel.pipe? id = some q) :
    (PipeOf id).run ctx = .ok (q, ctx) :=
  (privconst% ProvableZdr.Gate.Contracts.Launch.StatusHandler ProvableZdr.Gate.Proof.MarkerHistory.pipe_found) ctx found

private theorem readCount_kernel {ctx mid : Context} {n : Nat}
    (ran : readCount.run ctx = .ok (n,mid)) : mid.kernel = ctx.kernel := by
  obtain ⟨k,answers,events,growths,cpu⟩ := ctx
  cases answers with
  | nil => cases ran
  | cons a rest => cases a <;> (cases ran; try rfl)

theorem nonempty_interrupt {ctx last : Context} {fd file id q out}
    (held : ctx.kernel.openFiles.openFiles.get? fd = some file) (target : file.target = .pipe id)
    (found : ctx.kernel.pipe? id = some q) (live : q.isEmpty = false)
    (ran : (Syscalls.Pipe.interruptRead fd).run ctx = .ok (out,last)) : False := by
  unfold Syscalls.Pipe.interruptRead at ran
  simp only [StateT.run_bind, held_pipe held target, ok_bind, pipe_found ctx found, StateT.run_get,
    pure_bind, live, Bool.false_and, Bool.not_false, ite_true] at ran
  contradiction

/-- After a retry reads a nonempty pipe, the kernel still selects its caller
and retains the pipe description until the wait is released. -/
theorem nonempty_retry {ctx last : Context} {fd file id q out buffers len}
    (held : ctx.kernel.openFiles.openFiles.get? fd = some file) (target : file.target = .pipe id)
    (found : ctx.kernel.pipe? id = some q) (live : q.isEmpty = false) (safe : VM.NoKvm ctx.kernel)
    (ran : (Syscalls.Pipe.resumeRead fd buffers len).run ctx = .ok (out,last)) :
    (∃ v, out = .returns v) ∧ last.kernel.current = ctx.kernel.current ∧
      last.kernel.openFiles.openFiles.get? fd = some file ∧ VM.NoKvm last.kernel := by
  change ((GetPipe fd >>= _).run ctx) = _ at ran
  rw [StateT.run_bind,held_pipe held target] at ran
  change (Pass fd file id buffers len false).run ctx = .ok (out,last) at ran
  change ((PipeOf id >>= _).run ctx) = _ at ran
  rw [StateT.run_bind,pipe_found ctx found] at ran
  change ((if q.isEmpty then _ else _ : SysM Outcome).run ctx) = _ at ran
  simp only [live,Bool.false_eq_true,ite_false,StateT.run_bind] at ran
  cases rc : readCount.run ctx with
  | error err => rw [rc] at ran; contradiction
  | ok pair =>
  obtain ⟨copied, withCount⟩ := pair
  rw [rc,ok_bind] at ran
  cases sc : (Files.scatterWithCount buffers (q.peek len) copied).run withCount with
  | error err => rw [Contracts.Sink.discard_run_error sc] at ran; contradiction
  | ok pair =>
    obtain ⟨ended, after⟩ := pair
    rw [Contracts.Sink.discard_run sc,ok_bind] at ran
    by_cases bounded : copied ≤ (q.peek len).length
    case neg =>
      rw [Contracts.Sink.ofCount_run_over bounded] at ran
      contradiction
    rw [Contracts.Sink.ofCount_run bounded,ok_bind] at ran
    have tables : Contracts.Attempt.SameTables ctx.kernel after.kernel :=
      (readCount_kernel rc) ▸ (Contracts.Wire.scatterWithCount_readTables sc).toSameTables
    let used := q.consumedLength len copied
    let rem := q.consume used
    let saved := {after with kernel.pipes := after.kernel.pipes.insert id rem}
    let woke := {saved with kernel := saved.kernel.notifyPipeWriters id (Poll.writableMask.setWidth 32)}
    have stored : VM.NoKvm saved.kernel :=
      ⟨fun i f h => safe.files i f (tables.openFiles ▸ h), tables.kvm ▸ safe.vms⟩
    have atSaved : saved.kernel.openFiles.openFiles.get? fd = some file := tables.openFiles ▸ held
    have atWoke : woke.kernel.openFiles.openFiles.get? fd = some file :=
      Contracts.Sink.pipe_mapEpolls saved.kernel.openFiles _ atSaved target
    have cleanWoke : VM.NoKvm woke.kernel := VM.noKvm_mapEpolls stored _
    change ((if q.isFull && decide (rem.buffers.length < q.buffers.length)
      then _ else _ : SysM Outcome).run saved) = _ at ran
    split at ran <;>
      change ((if !false && !rem.isEmpty then _ else _ : SysM Outcome).run _) = _ at ran <;>
      split at ran
    all_goals
      obtain ⟨value, rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      refine ⟨⟨_, value.symm⟩, tables.current, ?_, ?_⟩
      · first
        | exact atSaved
        | exact atWoke
        | exact Contracts.Sink.pipe_mapEpolls saved.kernel.openFiles _ atSaved target
        | exact Contracts.Sink.pipe_mapEpolls woke.kernel.openFiles _ atWoke target
      · first
        | exact stored
        | exact cleanWoke
        | exact VM.noKvm_mapEpolls (k := saved.kernel) stored _
        | exact VM.noKvm_mapEpolls (k := woke.kernel) cleanWoke _

/-- Releasing the single description held by a scalar pipe wait preserves the
post-copy task and memory tables, including when the last reference is dropped.
Stated over `LinuxLemmas.Close`'s old view of the release fold. -/
theorem release_pipe_wait {k u : KernelData} {fd file id es} {addr : BitVec 64} {len : Nat}
    (held : k.openFiles.openFiles.get? fd = some file) (target : file.target = .pipe id) (safe : VM.NoKvm k)
    (released : k.releaseOpenFilesChecked ((Wait.pipeRead fd addr len).releaseOrder k.openFileHeld) = .ok (u,es)) :
    VM.ReleaseKept k u := by
  obtain ⟨fold, -⟩ := KernelData.releaseOpenFilesChecked_ok released
  change ([fd].filter fun f => !k.openFileHeld f).foldlM
    (fun current file => current.releaseOpenFileChecked file) k = _ at fold
  cases hold : k.openFileHeld fd with
  | true =>
    have none_ : [fd].filter (fun f => !k.openFileHeld f) = [] := by simp [hold]
    rw [none_] at fold
    cases fold
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,safe,rfl⟩
  | false =>
    have single : [fd].filter (fun f => !k.openFileHeld f) = [fd] := by simp [hold]
    rw [single, List.foldlM_cons] at fold
    cases once : k.releaseOpenFileChecked fd with
    | error err => rw [once] at fold; cases fold
    | ok mid =>
      rw [once] at fold
      cases fold
      obtain ⟨-, rfl⟩ := KernelData.releaseOpenFileChecked_ok once
      have same : k.releaseOpenFile fd = VM.releasedFileResources k fd := by
        unfold KernelData.releaseOpenFile VM.releasedFileResources
        simp only [hold,Bool.false_eq_true,ite_false,held,Option.map_some,target,
          OpenTarget.testSocket,OpenTarget.testPipe]
      rw [same]
      exact VM.releasedFileResources_kept safe fd

end ProvableZdr.Gate.Proof.Sub.KfProvenance
