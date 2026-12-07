import ProvableZdr.Gate.Proof.Machine.Extra.PipeWriteCopies
import ProvableZdr.Gate.Proof.Machine.Extra.PipeReadResult

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

set_option quotPrecheck false
local notation "WritePass" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass
local notation "SetPipe" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.setPipe
local notation "NotifyReaders" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyReaders
local notation "NotifyAfter" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite
local notation "WriteResult" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writeResult

/-- lean-x86: a pass reads its injected copy failure as a `WriteChoice` and the copy
loop sees it as `PipePass.failureOf` (`ProvableZdr.Gate.TraceProofs.PipeWritePass`). -/
def withPipeWriteFailure {α : Type} (chunks : List Nat) (f : Option (Nat × Errno × Nat) → SysM α) : SysM α := do
  let choice ← Syscalls.Pipe.WriteChoice.read chunks.length
  f (ProvableZdr.Gate.FrameProofs.PipePass.failureOf choice)

def finishPipeWrite (file : OpenFileId) (id : PipeId) (wasEmpty : Bool) (count written : Nat)
    (acc : PipeWriteAcc) : SysM Outcome := do
  let (bs,p,placed,stopped) := acc
  SetPipe id p
  let total := written + placed
  if let some e := stopped then
    NotifyAfter id false
    return .returns (WriteResult total e)
  if placed == count then
    NotifyAfter id false
    return .returns (BitVec.ofNat 64 total)
  if placed != 0 && (← getCurrentTask).signalPending then
    NotifyAfter id false
    return .returns (BitVec.ofNat 64 total)
  if wasEmpty then NotifyReaders id
  block (match bs with
    | [b] => .pipeWrite file (BitVec.ofNat 64 b.address) (count - placed) total
    | _ => .pipeWritev file bs (count - placed) total)

/-- The model's copy loop and tail for a blocking retry (`first = false`, so no merge), in the gate's
chunk handler and finish. -/
theorem passTail_retry (file : OpenFileId) (opened : OpenFile) (id : PipeId) (bs : List UserBuffer)
    (count written : Nat) (pipe : LinuxUser.Pipe) (failure : Option (Nat × Errno × Nat))
    (blocking : opened.hasFlag Files.OpenFlags.O_NONBLOCK = false) :
    ProvableZdr.Gate.FrameProofs.PipePass.passTail file opened id bs count written false pipe failure = (do
      let acc ← forIn (pipe.writeChunks count false).zipIdx ((bs,pipe,0,none) : PipeWriteAcc)
        (pipeWriteChunk (opened.hasFlag Files.OpenFlags.O_DIRECT) failure)
      finishPipeWrite file id pipe.isEmpty count written acc) := by
  unfold ProvableZdr.Gate.FrameProofs.PipePass.passTail
  dsimp only
  -- The loop bodies agree by evaluation once `first = false`, so `congr` closes the loop goal itself.
  congr 1
  all_goals first
    | (funext ⟨remaining,q,placed,stopped⟩
       simp only [finishPipeWrite,blocking,Bool.false_eq_true,ite_false,↓reduceIte]
       all_goals rfl)
    | (congr 1
       funext ⟨size,index⟩ ⟨remaining,q,placed,stopped⟩
       simp only [pipeWriteChunk,Bool.false_and,Bool.false_or,Bool.not_false,Bool.true_and,Bool.false_eq_true,
         ite_false,↓reduceIte]
       all_goals rfl)

/-- After the held descriptor and its reader are checked, a blocking write retry
parses its fault selection, walks the saved iterator, and publishes the new pipe. -/
theorem pipe_retry_reader_run {c : Context} {file opened id pipe} (bs : List UserBuffer) (count written : Nat)
    (fileRow : c.kernel.openFiles.openFiles.get? file = some opened) (target : opened.target = .pipe id)
    (live : c.kernel.pipe? id = some pipe) (reader : c.kernel.pipeHasReader id = true)
    (blocking : opened.hasFlag Files.OpenFlags.O_NONBLOCK = false) :
    (Pipe.resumeWrite file bs count written).run c =
      (withPipeWriteFailure (pipe.writeChunks count false) fun failure => do
        let acc ← forIn (pipe.writeChunks count false).zipIdx ((bs,pipe,0,none) : PipeWriteAcc)
          (pipeWriteChunk (opened.hasFlag Files.OpenFlags.O_DIRECT) failure)
        finishPipeWrite file id pipe.isEmpty count written acc).run c := by
  unfold Pipe.resumeWrite
  rw [StateT.run_bind,held_pipe_run fileRow target,Contracts.Wire.ok_bind]
  dsimp only
  rw [show WritePass file opened id bs count written false =
      ProvableZdr.Gate.FrameProofs.PipePass.writePass file opened id bs count written false by
    rw [← ProvableZdr.Gate.FrameProofs.PipePass.writePassChoice_eq]; rfl]
  unfold ProvableZdr.Gate.FrameProofs.PipePass.writePass withPipeWriteFailure
  simp only [passTail_retry _ _ _ _ _ _ _ _ blocking]
  have lookup : (ProvableZdr.Gate.FrameProofs.PipePass.pipeOf id).run c = .ok (pipe,c) := pipe_lookup_run live
  rw [StateT.run_bind,lookup,Contracts.Wire.ok_bind]
  simp only [StateT.run_bind,StateT.run_get,pure_bind,reader,Bool.not_true,Bool.false_eq_true,ite_false]
  all_goals rfl

def afterPipeSigpipe (id : PipeId) (written : Nat) (out : Outcome) : SysM Outcome := do
  NotifyAfter id false
  if out matches .exits then return .exits
  return .returns (WriteResult written .EPIPE)

theorem pipe_closed_run {c : Context} {file opened id pipe tid t}
    (fileRow : c.kernel.openFiles.openFiles.get? file = some opened) (target : opened.target = .pipe id)
    (live : c.kernel.pipe? id = some pipe) (closed : c.kernel.pipeHasReader id = false)
    (current : c.kernel.current = some tid) (row : c.kernel.currentTask? = some t) (bs : List UserBuffer) (n written : Nat) :
    (Pipe.resumeWrite file bs n written).run c =
      (Tkill.send tid t Signal.SIGPIPE Signal.SI_USER >>= afterPipeSigpipe id written).run c := by
  have on : getCurrent.run c = .ok (tid,c) := by simp [getCurrent,StateT.run_bind,current]; rfl
  have task : getCurrentTask.run c = .ok (t,c) := by simp [getCurrentTask,StateT.run_bind,row]; rfl
  unfold Pipe.resumeWrite
  rw [StateT.run_bind,held_pipe_run fileRow target,Contracts.Wire.ok_bind]
  dsimp only
  rw [Contracts.Reply.pipe_write_pass_def,StateT.run_bind,pipe_lookup_run live,Contracts.Wire.ok_bind]
  simp only [StateT.run_bind,StateT.run_get,pure_bind,closed,Bool.not_false,ite_true,on,task,Contracts.Wire.ok_bind]
  rfl


end ProvableZdr.Gate.Proof.Extra.KernelStop
