import ProvableZdr.Gate.Proof.Sub.HandlerWalks.QuietResume
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PipeCopy
import ProvableZdr.Gate.Proof.Machine.Extra.PipeReadRetry
import ProvableZdr.Gate.Contracts.Sink.Close
import ProvableZdr.Gate.Contracts.Sink.Read
import ProvableZdr.Gate.LinuxLemmas.Close
import LinuxUserProofs.VM.Close

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open LinuxUser.Syscalls.Files Contracts
open ProvableZdr.Gate.Proof.Files.WriteActions

/-- The original open description is still a pipe while the retry body runs. -/
structure HeldPipe (file : OpenFileId) (selected : Option Tid) (k : KernelData) : Prop where
  current : k.current = selected
  entry : ∃ opened id, k.openFiles.openFiles.get? file = some opened ∧ opened.target = .pipe id
  clean : VM.NoKvm k

private theorem HeldPipe.mapEpolls {file selected k} (h : HeldPipe file selected k) (f : Epoll.State → Epoll.State) :
    HeldPipe file selected {k with openFiles := k.openFiles.mapEpolls f} := by
  obtain ⟨opened,id,atFile,target⟩ := h.entry
  exact ⟨h.current,⟨opened,id,Sink.pipe_mapEpolls _ _ atFile target,target⟩,VM.noKvm_mapEpolls h.clean f⟩

private theorem HeldPipe.stores {file selected k u} (h : HeldPipe file selected k) (edits : KernelFrame.StoreEdits k u) :
    HeldPipe file selected u := by
  cases Procs.MemoryFrame.of_stores edits
  exact ⟨h.current,h.entry,⟨h.clean.files,h.clean.vms⟩⟩

namespace HeldPipe
variable {file : OpenFileId} {selected : Option Tid}
local notation "Keeps" => KernelKeeps (HeldPipe file selected)

private theorem loop {α β : Type} (xs : List α) (z : β) (f : α → β → SysM (ForInStep β))
    (each : ∀ x a, Keeps (f x a)) : Keeps (forIn xs z f) := by
  induction xs generalizing z with
  | nil => exact KernelKeeps.ret z
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply KernelKeeps.seq (each x z)
    rintro (a|a)
    · exact KernelKeeps.ret _
    · exact ih _

private theorem counted (addr bytes n full) : Keeps (writeUserBytesWithCount addr bytes n full) :=
  fun old ran => old.stores (Quiet.Retry.writeCountEdits ran)

private theorem update (f : KernelData → KernelData) (keep : ∀ k, HeldPipe file selected k → HeldPipe file selected (f k)) :
    Keeps (modifyKernel f) := by
  intro c next v old ran
  cases ran
  exact keep _ old

local macro "held_step" : tactic => `(tactic| first
  | with_reducible exact KernelKeeps.getState
  | with_reducible exact KernelKeeps.answer
  | with_reducible apply KernelKeeps.ret
  | with_reducible apply KernelKeeps.stop
  | with_reducible apply KernelKeeps.branch
  | with_reducible refine KernelKeeps.seq ?_ (fun _ => ?_)
  | dsimp only
  | split)

/-- On lean-x86 the scatter copies with `writeUserBytesEnd`, whose run is
`writeUserBytesWithCount`'s with the end in place of the completion flag. -/
private theorem copiedEnd (addr bytes n full) : Keeps (writeUserBytesEnd addr bytes n full) := by
  intro c last ended old ran
  have whole : (writeUserBytesWithCount addr bytes n full).run c = .ok (ended == .completed, last) := by
    unfold writeUserBytesWithCount
    rw [StateT.run_bind, ran]
    rfl
  exact counted addr bytes n full old whole

private theorem scatter (buffers bytes count) : Keeps (scatterWithCount buffers bytes count) := by
  unfold scatterWithCount
  repeat' first | with_reducible apply copiedEnd | with_reducible refine loop _ _ _ (fun _ _ => ?_) | held_step

private theorem readCountKeeps : Keeps readCount := by
  unfold readCount
  repeat' held_step

private theorem discardKeeps {α : Type} {a : SysM α} (kept : Keeps a) : Keeps (discard a) := by
  intro ctx next v old ran
  cases one : a.run ctx with
  | error e => rw [Sink.discard_run_error one] at ran; cases ran
  | ok pair =>
    obtain ⟨x, mid⟩ := pair
    rw [Sink.discard_run one] at ran
    cases ran
    exact kept old one

private theorem ofCountKeeps (available count : Nat) : Keeps (Syscalls.Pipe.ReadChoice.ofCount available count) := by
  unfold Syscalls.Pipe.ReadChoice.ofCount
  repeat' held_step

private theorem block (w : Wait) : Keeps (Syscalls.block w) := by
  intro ctx next out old ran
  obtain ⟨_,_,_,_,_,_,_,eq⟩ := Attempt.block_run_frame ran
  rw [eq]
  exact ⟨old.current,old.entry,⟨old.clean.files,old.clean.vms⟩⟩

local macro "pipe_def " name:ident : tactic =>
  `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Pipe name.getId.eraseMacroScopes)))

private theorem pass (opened id buffers n first) : Keeps
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass) file opened id buffers n first) := by
  pipe_def LinuxUser.Syscalls.Pipe.readPass
  repeat' first
    | with_reducible apply readCountKeeps
    | (with_reducible apply discardKeeps; exact scatter _ _ _)
    | with_reducible apply ofCountKeeps
    | with_reducible apply block
    | (with_reducible apply update; intro k held; exact held.mapEpolls _)
    | (with_reducible apply update; intro k held; exact ⟨held.current,held.entry,⟨held.clean.files,held.clean.vms⟩⟩)
    | pipe_def LinuxUser.Syscalls.Pipe.pipeOf
    | pipe_def LinuxUser.Syscalls.Pipe.setPipe
    | pipe_def LinuxUser.Syscalls.Pipe.notifyReaders
    | pipe_def LinuxUser.Syscalls.Pipe.notifyWriters
    | held_step
  all_goals apply update; intro k held; exact held.mapEpolls _

theorem resumeBody (buffers count) : Keeps (Pipe.resumeRead file buffers count) := by
  unfold Pipe.resumeRead
  repeat' first | with_reducible apply pass | pipe_def LinuxUser.Syscalls.Pipe.getPipe | held_step

end HeldPipe

/-- Releasing the saved pipe emits no events. If it was the last reference the kernel drops
its resources while preserving the caller's task and address-space tables. Stated over
`LinuxLemmas.Close`'s old view of the release fold, whose events are the release's socket outputs. -/
theorem release_pipe_kept {file sel k u es} (held : HeldPipe file sel k) (order : List OpenFileId)
    (single : order = [file].filter (fun f => !k.openFileHeld f))
    (done_ : k.releaseOpenFilesChecked order = .ok (u,es)) :
    es = [] ∧ u.drivers.nsmRequests = k.drivers.nsmRequests ∧ VM.ReleaseKept k u := by
  rw [single] at done_
  obtain ⟨fold, rfl⟩ := KernelData.releaseOpenFilesChecked_ok done_
  cases hold : k.openFileHeld file with
  | true =>
    have none_ : [file].filter (fun f => !k.openFileHeld f) = [] := by simp [hold]
    rw [none_] at fold
    cases fold
    exact ⟨KernelData.releaseOutputs_self k,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,held.clean,rfl⟩
  | false =>
    obtain ⟨opened,id,hit,target⟩ := held.entry
    have one : [file].filter (fun f => !k.openFileHeld f) = [file] := by simp [hold]
    rw [one, List.foldlM_cons] at fold
    cases once : k.releaseOpenFileChecked file with
    | error e => rw [once] at fold; cases fold
    | ok mid =>
      rw [once] at fold
      cases fold
      obtain ⟨-, rfl⟩ := KernelData.releaseOpenFileChecked_ok once
      have same : k.releaseOpenFile file = VM.releasedFileResources k file := by
        unfold KernelData.releaseOpenFile VM.releasedFileResources
        simp only [hold,Bool.false_eq_true,ite_false,hit,Option.map_some,target,
          OpenTarget.testSocket,OpenTarget.testPipe]
      rw [same]
      have rest := VM.releasedFileResources_kept held.clean file
      refine ⟨KernelData.releaseOutputs_of_sockets rest.sockets,?_,rest⟩
      simp only [VM.releasedFileResources,VM.releaseDriver_noKvm held.clean,hit,target,OpenTarget.testPipe,KernelData.dropUnopenedPipes]
      repeat' split <;> rfl

theorem release_pipe {file sel k u es} (held : HeldPipe file sel k) (order : List OpenFileId)
    (single : order = [file].filter (fun f => !k.openFileHeld f))
    (done_ : k.releaseOpenFilesChecked order = .ok (u,es)) :
    es = [] ∧ u.drivers.nsmRequests = k.drivers.nsmRequests ∧ u.tasks = k.tasks ∧ u.spaces = k.spaces ∧ VM.NoKvm u := by
  obtain ⟨empty,log,kept⟩ := release_pipe_kept held order single done_
  exact ⟨empty,log,kept.tasks,kept.spaces,kept.noKvm⟩

theorem pipe_from_run {c next : Context} {file buffers count out}
    (run : (Pipe.resumeRead file buffers count).run c = .ok (out,next)) :
    ∃ f id, c.kernel.openFiles.openFiles.get? file = some f ∧ f.target = .pipe id ∧
      ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass) file f id buffers count false).run c =
        .ok (out,next) := by
  unfold Pipe.resumeRead at run
  obtain ⟨⟨f,id⟩,mid,lookup,body⟩ := Attempt.run_bind_ok run
  change ((do let some f := (← get).kernel.openFiles.openFiles.get? file | throw .heldOpenFileMissing
              match f.target.testPipe with
              | .is p => pure (f,p)
              | .isNot | .unknown => throw (.invariant "the open description a blocked pipe call waits on is not a pipe")
            : SysM (OpenFile × PipeId)).run c) = _ at lookup
  have tail := Transfers.run_get_bind lookup
  split at tail <;> try contradiction
  rename_i opened found
  cases target : opened.target <;> simp [target,OpenTarget.testPipe] at tail
  all_goals obtain ⟨rfl,rfl,rfl⟩ := tail <;> exact ⟨_,_,found,target,body⟩

/-- Between retry selection and driver release, the file release can only change pipe and open
file data. The caller and the pages written by the read body still exist at the observed edge. -/
inductive PipeRetryFrame (k : KernelData) (task : Task) (entry : SyscallEntry)
    (wait : Wait) (file : OpenFileId) (buffers : List UserBuffer) (count : Nat) (u : KernelData) : Prop
  | mk {grown : KernelData} {start mid : Context} {out : Syscalls.Outcome} {committed} :
    KernelFrame.Grows k grown → start.kernel = Resume.started grown pid1 task entry →
    (Pipe.resumeRead file buffers count).run start = .ok (out,mid) →
    mid.kernel.current = some pid1 → Resume.Recorded wait entry mid.kernel out committed →
    u.tasks = committed.tasks → u.spaces = mid.kernel.spaces → PipeRetryFrame k task entry wait file buffers count u

/-- Both forms of actual pipe-read retry have the same observation, independent of the saved
register number. Accepted lookup and the read body identify the pipe even on reblock. -/
theorem pipe_retry_frame {h s w answers u es t entry wait file buffers count}
    (inv : Invariant installed h s w) (found : s.external.task? pid1 = some t)
    (phase : t.phase = .blocked entry wait)
    (which : (waitOperations pid1 t entry wait).resume = .asCurrent (Pipe.resumeRead file buffers count))
    (gate : GateWait wait)
    (one : ∀ k : KernelData, wait.releaseOrder k.openFileHeld = [file].filter (!k.openFileHeld ·))
    (step : Engine.step P s (.resume pid1 answers) = .next u es) :
    es = [] ∧ u.external.drivers.nsmRequests = s.external.drivers.nsmRequests ∧
      PipeRetryFrame s.external t entry wait file buffers count u.external := by
  obtain ⟨r,run,_⟩ := Attempt.resume_step_run step
  obtain ⟨post,events⟩ := Reply.accepted_resume run step
  obtain ⟨outer,last,_,grew,empty,took,ev,log,endKernel⟩ := resume_envelope run
  have before := grew.quiet
  have row : outer.kernel.task? pid1 = some t := by simpa only [KernelData.task?,before.tasks] using found
  obtain ⟨clean,initial⟩ := grew.induct_state (A := fun k => VM.NoKvm k ∧ k.drivers.nsmRequests = s.external.drivers.nsmRequests)
    ⟨inv.endpoint.noKvm,rfl⟩ (by intro k id n len reg hit old; unfold StackGrowth.grow
                                 split <;> exact ⟨⟨old.1.files,old.1.vms⟩,old.2⟩)
  have off := pid1_resume_off_cpu found phase step
  obtain @⟨src,mid,out,committed,notes,kernel,first,body,record,release,append⟩ :=
    regular_trace row phase (before.current ▸ off) (inv.endpoint.pid1Quiet.not_pending found)
      which gate (fun ran => pipe_resume_shape _ _ _ ran) took
  obtain ⟨f,id,atFile,target,_⟩ := pipe_from_run body
  have opened : HeldPipe file (some pid1) src.kernel := by
    refine ⟨kernel ▸ rfl,⟨_,_,atFile,target⟩,?_⟩
    rw [kernel]
    exact ⟨clean.files,clean.vms⟩
  have held := HeldPipe.resumeBody buffers count opened body
  let final := {committed with current := Resume.restoredSelection outer.kernel committed out}
  have doneHeld : HeldPipe file final.current final := by
    cases record <;> exact ⟨rfl,held.entry,⟨held.clean.files,held.clean.vms⟩⟩
  obtain ⟨silent,logKept,tasks,spaces,clean'⟩ := release_pipe doneHeld _ (one final) release
  have keptNsm : final.drivers.nsmRequests = mid.kernel.drivers.nsmRequests := by cases record <;> rfl
  have keptSpaces : final.spaces = mid.kernel.spaces := by cases record <;> rfl
  have postKernel := post.trans (endKernel clean')
  refine ⟨?_,?_,.mk grew kernel body held.current record ?_ ?_⟩
  · rw [events,ev,append,silent,List.append_nil,Reply.TransferEvents.pipeReadResume _ _ _ body,first,empty]
  · rw [post,log,logKept,keptNsm,Nsm.pipeResume _ _ _ body,kernel]
    exact initial
  · rw [postKernel,tasks]
  · rw [postKernel,spaces,keptSpaces]

end ProvableZdr.Gate.Proof.Sub.HandlerWalks
