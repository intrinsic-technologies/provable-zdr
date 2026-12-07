import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedFd.WritePipeChunks
import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedFd.RetryHandler
import ProvableZdr.Gate.Proof.Machine.Extra.PipeWriteReader

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls

set_option quotPrecheck false
local notation "SetPipe" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.setPipe
local notation "NotifyReaders" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyReaders
local notation "NotifyAfter" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite
local notation "WriteResult" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writeResult

private def finishInitial (file : OpenFileId) (opened : OpenFile) (id : PipeId)
    (empty : Bool) (count : Nat) (acc : PipeWriteAcc) : SysM Outcome := do
  let (bs,p,placed,stopped) := acc
  SetPipe id p
  if let some e := stopped then
    NotifyAfter id true
    return .returns (WriteResult placed e)
  if placed == count then
    NotifyAfter id true
    return .returns (BitVec.ofNat 64 placed)
  if opened.hasFlag Files.OpenFlags.O_NONBLOCK then
    NotifyAfter id true
    return .returns (WriteResult placed .EAGAIN)
  if placed != 0 && (← getCurrentTask).signalPending then
    NotifyAfter id true
    return .returns (BitVec.ofNat 64 placed)
  if empty then NotifyReaders id
  block (match bs with
    | [b] => .pipeWrite file (BitVec.ofNat 64 b.address) (count-placed) placed
    | _ => .pipeWritev file bs (count-placed) placed)

/-- The model's copy loop and tail for a scalar first pass (`first = true`, nothing written before),
in the gate's chunk handler and finish. -/
private theorem passTail_initial (file : OpenFileId) (opened : OpenFile) (id : PipeId) (bs : List UserBuffer)
    (count : Nat) (pipe : LinuxUser.Pipe) (failure : Option (Nat × Errno × Nat)) :
    ProvableZdr.Gate.FrameProofs.PipePass.passTail file opened id bs count 0 true pipe failure = (do
      let acc ← forIn (pipe.writeChunks count true).zipIdx ((bs,pipe,0,none) : PipeWriteAcc)
        (initialPipeChunk (pipe.mergeLength count != 0) (opened.hasFlag Files.OpenFlags.O_DIRECT) failure)
      finishInitial file opened id pipe.isEmpty count acc) := by
  unfold ProvableZdr.Gate.FrameProofs.PipePass.passTail
  dsimp only
  -- The loop bodies agree by evaluation once `first = true`, so `congr` may close the loop goal itself.
  congr 1
  all_goals first
    | (funext ⟨remaining,q,placed,stopped⟩
       simp only [finishInitial,Nat.zero_add,↓reduceIte]
       all_goals rfl)
    | (congr 1
       funext ⟨size,index⟩ ⟨remaining,q,placed,stopped⟩
       simp only [initialPipeChunk,Bool.true_and]
       all_goals rfl)

private theorem initialReaderRun {c : Context} {file opened id pipe} (b n : BitVec 64)
    (live : c.kernel.pipe? id = some pipe) (reader : c.kernel.pipeHasReader id = true)
    (pos : min n.toNat Files.maxRwCount != 0) :
    (Pipe.write file opened id b n).run c =
      let count := min n.toNat Files.maxRwCount
      let bs : List UserBuffer := [⟨b.toNat,count⟩]
      (withPipeWriteFailure (pipe.writeChunks count true) fun failure => do
        let acc ← forIn (pipe.writeChunks count true).zipIdx ((bs,pipe,0,none) : PipeWriteAcc)
          (initialPipeChunk (pipe.mergeLength count != 0) (opened.hasFlag Files.OpenFlags.O_DIRECT) failure)
        finishInitial file opened id pipe.isEmpty count acc).run c := by
  rw [ProvableZdr.Gate.FrameProofs.PipePass.write_eq]
  simp only [beq_eq_false_iff_ne.mpr (bne_iff_ne.mp pos),Bool.false_eq_true,ite_false]
  unfold ProvableZdr.Gate.FrameProofs.PipePass.writePass withPipeWriteFailure
  simp only [passTail_initial]
  have lookup : (ProvableZdr.Gate.FrameProofs.PipePass.pipeOf id).run c = .ok (pipe,c) := pipe_lookup_run live
  rw [StateT.run_bind,lookup,Contracts.Wire.ok_bind]
  simp only [StateT.run_bind,StateT.run_get,pure_bind,reader,Bool.not_true,Bool.false_eq_true,ite_false]
  all_goals rfl

private def launchPost (out : Outcome) (k : KernelData) : Prop :=
  match out with
  | .returns _ => ∃ t, k.currentTask? = some t ∧ VM.NoKvm k
  | _ => True

private theorem finishSafe {c : Context} {tid t entry} (file opened id wasEmpty count) (acc : PipeWriteAcc)
    (on : c.kernel.current = some tid) (atTask : c.kernel.currentTask? = some t)
    (phase : t.phase = .syscall entry) (clean : VM.NoKvm c.kernel) :
    ∃ out last, (finishInitial file opened id wasEmpty count acc).run c = .ok (out,last) ∧ launchPost out last.kernel := by
  obtain ⟨bs,p,placed,stopped⟩ := acc
  let updated := {c with kernel := {c.kernel with pipes := c.kernel.pipes.insert id p}}
  let notified := {updated with kernel := updated.kernel.notifyPipeReaders id (Poll.readableMask.setWidth 32)}
  have set : (SetPipe id p).run c = .ok ((),updated) := rfl
  have got : getCurrentTask.run updated = .ok (t,updated) := by
    simp [getCurrentTask,StateT.run_bind,show updated.kernel.currentTask? = some t from atTask]; rfl
  have notifiedSafe (v : BitVec 64) :
      ∃ out last, ((NotifyAfter id true) >>= fun _ => pure (Outcome.returns v)).run updated = .ok (out,last) ∧ launchPost out last.kernel :=
    ⟨_,notified,rfl,t,atTask,(VM.noKvm_mapEpolls (show VM.NoKvm updated.kernel from ⟨clean.files,clean.vms⟩) _).files,clean.vms⟩
  have sleep (x : Context) (on' : x.kernel.current = some tid) (t' : x.kernel.currentTask? = some t) (wait : Wait) :
      ∃ out last, (block wait).run x = .ok (out,last) ∧ launchPost out last.kernel := by
    refine ⟨.blocked,{x with kernel := x.kernel.setTask tid {t with phase := .blocked entry wait}},?_,True.intro⟩
    simp [block,getCurrentTask,getSyscallEntry,getCurrent,modifyCurrentTask,modifyKernel,
      on',t',phase,bind,StateT.bind,get,getThe,MonadStateOf.get,StateT.get,pure,StateT.pure,StateT.run,Except.bind,Except.pure]
    rfl
  unfold finishInitial
  dsimp only
  rw [StateT.run_bind,set,Contracts.Wire.ok_bind]
  cases stopped with
  | some e => exact notifiedSafe _
  | none =>
    dsimp only
    split
    · exact notifiedSafe _
    split
    · exact notifiedSafe _
    rw [StateT.run_bind,got,Contracts.Wire.ok_bind]
    dsimp only
    split
    · exact notifiedSafe _
    split
    · exact sleep notified on atTask _
    · exact sleep updated on atTask _

theorem scalarPipeWriteWithReader {c : Context} {file opened id pipe tid t entry sp} (b n : BitVec 64)
    (active : c.failedGrowths ≠ none) (live : c.kernel.pipe? id = some pipe)
    (reader : c.kernel.pipeHasReader id = true) (on : c.kernel.current = some tid)
    (row : c.kernel.currentTask? = some t) (phase : t.phase = .syscall entry)
    (space : c.kernel.currentSpace? = some sp) (clean : VM.NoKvm c.kernel)
    (ranges : copyRanges c.kernel t .read [⟨b.toNat,min n.toNat Files.maxRwCount⟩] 0 (min n.toNat Files.maxRwCount))
    (packet : pipe.externalReaders = 0 ∨ opened.hasFlag Files.OpenFlags.O_DIRECT = false) :
    AttemptResult c ((Pipe.write file opened id b n).run c) := by
  by_cases zero : min n.toNat Files.maxRwCount = 0
  · simp only [Pipe.write,zero,beq_self_eq_true,ite_true,StateT.run_pure]
    exact ⟨t,row,clean⟩
  rw [initialReaderRun b n live reader (bne_iff_ne.mpr zero)]
  let count := min n.toNat Files.maxRwCount
  have convert (res : Except Stop (Outcome × Context))
      (ok : match res with | .error why => ReadStop c.kernel c why | .ok (out,last) => launchPost out last.kernel) :
      AttemptResult c res := by
    cases res with
    | error => exact ok
    | ok pair => obtain ⟨out,last⟩ := pair; cases out <;> exact ok
  apply convert
  apply (privconst% ProvableZdr.Gate.Proof.Machine.Extra.PipeWriteReader
    ProvableZdr.Gate.Proof.Extra.KernelStop.Checked.select) _ _ c rfl active
  intro failure
  apply (privconst% ProvableZdr.Gate.Proof.Machine.Extra.PipeWriteReader
    ProvableZdr.Gate.Proof.Extra.KernelStop.Checked.bind) (initialPipeCopies pipe (opened.hasFlag Files.OpenFlags.O_DIRECT) failure packet row space ranges)
  intro acc mid same active'
  obtain ⟨out,last,ran,post⟩ := finishSafe (c := mid) file opened id pipe.isEmpty count acc
    (same ▸ on) (same ▸ row) phase (same ▸ clean)
  rw [ran]
  exact post

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
