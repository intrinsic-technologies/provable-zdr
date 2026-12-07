import ProvableZdr.Gate.Proof.EngineProjection.FirstWriteChunks
import ProvableZdr.Gate.Proof.Machine.Extra.PipeWriteReader

namespace ProvableZdr.Gate.Proof.EngineProjectionCases.FirstWrite
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Extra.KernelStop

set_option quotPrecheck false
local notation "SetPipe" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.setPipe
local notation "NotifyReaders" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyReaders
local notation "NotifyAfter" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite
local notation "WriteResult" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writeResult

local notation "Active" => privconst% ProvableZdr.Gate.Proof.Machine.Extra.PipeWriteFinish ProvableZdr.Gate.Proof.Extra.KernelStop.Active
local notation "Completes" => privconst% ProvableZdr.Gate.Proof.Machine.Extra.PipeWriteFinish ProvableZdr.Gate.Proof.Extra.KernelStop.Completes
local notation "emitReturn" => privconst% ProvableZdr.Gate.Proof.Machine.Extra.PipeWriteFinish ProvableZdr.Gate.Proof.Extra.KernelStop.emitReturn
local notation "sleep" => privconst% ProvableZdr.Gate.Proof.Machine.Extra.PipeWriteFinish ProvableZdr.Gate.Proof.Extra.KernelStop.sleep
local notation "afterAction" => privconst% ProvableZdr.Gate.Proof.Machine.Extra.PipeWriteFinish ProvableZdr.Gate.Proof.Extra.KernelStop.afterAction
local notation "storePipe" => privconst% ProvableZdr.Gate.Proof.Machine.Extra.PipeWriteFinish ProvableZdr.Gate.Proof.Extra.KernelStop.store
local notation "readers" => privconst% ProvableZdr.Gate.Proof.Machine.Extra.PipeWriteFinish ProvableZdr.Gate.Proof.Extra.KernelStop.readers
local notation "afterTask" => privconst% ProvableZdr.Gate.Proof.Machine.Extra.PipeWriteFinish ProvableZdr.Gate.Proof.Extra.KernelStop.afterTask

def finish (file : OpenFileId) (id : PipeId) (wasEmpty : Bool) (count written : Nat)
    (acc : PipeWriteAcc) : SysM Outcome := do
  let (bs,p,placed,stopped) := acc
  SetPipe id p
  let total := written + placed
  if let some e := stopped then
    NotifyAfter id true
    return .returns (WriteResult total e)
  if placed == count then
    NotifyAfter id true
    return .returns (BitVec.ofNat 64 total)
  if placed != 0 && (← getCurrentTask).signalPending then
    NotifyAfter id true
    return .returns (BitVec.ofNat 64 total)
  if wasEmpty then NotifyReaders id
  block (match bs with
    | [b] => .pipeWrite file (BitVec.ofNat 64 b.address) (count - placed) total
    | _ => .pipeWritev file bs (count - placed) total)


/-- The model's copy loop and tail for a blocking first pass (`first = true`), in the walk above and
`finish`. -/
theorem passTail_first (file : OpenFileId) (opened : OpenFile) (id : PipeId) (bs : List UserBuffer)
    (count written : Nat) (pipe : LinuxUser.Pipe) (failure : Option (Nat × Errno × Nat))
    (blocking : opened.hasFlag Files.OpenFlags.O_NONBLOCK = false) :
    ProvableZdr.Gate.FrameProofs.PipePass.passTail file opened id bs count written true pipe failure = (do
      let acc ← walk pipe bs count (opened.hasFlag Files.OpenFlags.O_DIRECT) failure
      finish file id pipe.isEmpty count written acc) := by
  unfold ProvableZdr.Gate.FrameProofs.PipePass.passTail walk
  dsimp only
  -- The loop bodies agree by evaluation once `first = true`, so `congr` may close the loop goal itself.
  congr 1
  all_goals first
    | (funext ⟨remaining,q,placed,stopped⟩
       simp only [finish,blocking,Bool.false_eq_true,ite_false,↓reduceIte]
       all_goals rfl)
    | (congr 1
       funext ⟨size,index⟩ ⟨remaining,q,placed,stopped⟩
       simp only [chunk,Bool.true_and]
       all_goals rfl)

private theorem firstNotify (file tid t id) (c : Context) (ready : Active file tid t c.kernel) :
    ∃ last, (NotifyAfter id true).run c = .ok ((),last) ∧ Active file tid t last.kernel :=
  readers file tid t id c ready

/-- The initial write wakes readers before returning. When blocked it saves the remaining iterator. -/
theorem finish_done {c : Context} {file tid t entry} (id wasEmpty count written) (acc : PipeWriteAcc)
    (files : PipeFiles file c.kernel) (current : c.kernel.current = some tid) (task : c.kernel.currentTask? = some t)
    (phase : t.phase = .syscall entry) (bound : written + acc.2.2.1 ≤ Files.maxRwCount)
    (errors : ∀ e, acc.2.2.2 = some e → e = .ENOMEM ∨ e = .EFAULT) :
    ∃ out last, (finish file id wasEmpty count written acc).run c = .ok (out,last) ∧
      PipeReadDone file tid t entry out last.kernel := by
  obtain ⟨bs,pipe,placed,stopped⟩ := acc
  have ordinary : Errno.restartCode? (BitVec.ofNat 64 (written+placed)) = none := by
    apply VM.restartCode?_eq_none_of_lt
    change written + placed ≤ 0x7ffff000 at bound
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  suffices all : Completes file tid t entry (finish file id wasEmpty count written (bs,pipe,placed,stopped)) from
    all c ((privconst% ProvableZdr.Gate.Proof.Machine.Extra.PipeWriteFinish ProvableZdr.Gate.Proof.Extra.KernelStop.Active.mk) files current task)
  unfold finish
  dsimp only
  apply afterAction (storePipe file tid t id pipe)
  cases stopped with
  | some e =>
    apply afterAction (firstNotify file tid t id)
    apply emitReturn
    change Errno.restartCode? (if written+placed == 0 then e.result else BitVec.ofNat 64 (written+placed)) = none
    split
    · rcases errors e rfl with rfl | rfl <;> decide
    · exact ordinary
  | none =>
    repeat' (try dsimp only) <;> first
      | with_reducible apply emitReturn _ ordinary
      | with_reducible apply sleep phase
      | with_reducible apply afterAction (firstNotify file tid t id)
      | with_reducible apply afterAction (readers file tid t id)
      | with_reducible apply afterTask
      | split


end ProvableZdr.Gate.Proof.EngineProjectionCases.FirstWrite
