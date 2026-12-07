import ProvableZdr.Gate.Contracts.Sink.Read
import ProvableZdr.Gate.Contracts.Attempt.Private

/-! # Composite pipe read pass lemma (lean-x86)

In lean-x86, `Pipe.readPass` performs three consecutive steps: `readCount`,
`scatterWithCount buffers bytes copied` (discarding `CopyEnd`), and
`ReadChoice.ofCount bytes.length copied`.

`oldReadPass` groups those three steps into `Contracts.Sink.scatterRead`, and `readPass_eq`
proves the private `Pipe.readPass` equal to `oldReadPass` so handler walks can case-split on a
single `scatterRead` step. -/

namespace ProvableZdr.Gate.LinuxLemmas.PipeRead
open LinuxUser LinuxUser.Syscalls

set_option quotPrecheck false
local notation "Pass" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass
local notation "PipeOf" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf
local notation "SetPipe" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.setPipe
local notation "NotifyReaders" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyReaders
local notation "NotifyWriters" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyWriters
local notation "NonBlockingWaitGap" =>
  privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.nonBlockingWaitGap

/-- `Pipe.readPass` rewritten with its counted copy grouped into `scatterRead`. -/
def oldReadPass (file : OpenFileId) (opened : OpenFile) (id : PipeId) (buffers : List UserBuffer)
    (count : Nat) (first : Bool) : SysM Outcome := do
  let pipe ← PipeOf id
  if pipe.isEmpty then
    if !(← get).kernel.pipeHasWriter id then return .returns 0
    if opened.hasFlag Files.OpenFlags.O_NONBLOCK then throw NonBlockingWaitGap
    return ← block (match buffers with
      | [b] => .pipeRead file (BitVec.ofNat 64 b.address) count
      | _ => .pipeReadv file buffers count)
  let bytes := pipe.peek count
  let copied ← Contracts.Sink.scatterRead buffers bytes
  let consumed := pipe.consumedLength count copied
  let after := pipe.consume consumed
  SetPipe id after
  if pipe.isFull && after.buffers.length < pipe.buffers.length then NotifyWriters id
  if !first && !after.isEmpty then NotifyReaders id
  return .returns (if consumed == 0 then Errno.EFAULT.result else BitVec.ofNat 64 consumed)

theorem readPass_eq (file : OpenFileId) (opened : OpenFile) (id : PipeId)
    (buffers : List UserBuffer) (count : Nat) (first : Bool) :
    Pass file opened id buffers count first = oldReadPass file opened id buffers count first := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readPass))))
  unfold oldReadPass Contracts.Sink.scatterRead
  simp only [bind_assoc, pure_bind]
  all_goals rfl

end ProvableZdr.Gate.LinuxLemmas.PipeRead
