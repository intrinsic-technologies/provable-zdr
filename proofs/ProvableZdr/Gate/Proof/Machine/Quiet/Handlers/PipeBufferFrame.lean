import ProvableZdr.Gate.Proof.Machine.Carried
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeBufferRows
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeBufferVector
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeExec
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Proof.ReadTail.PipeBuffersValid
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Quiet.Handlers

theorem readv : ReplyRow 19 := by
  apply dispatch (rfl : catalog.lookup 19 = some _)
  intro s mi raw answers cpu last out ran
  exact transfer mi (fun sockets ready body => PreservesBuffers.readvExecute _ sockets ready body) ran

theorem writev : ReplyRow 20 := by
  apply dispatch (rfl : catalog.lookup 20 = some _)
  intro s mi raw answers cpu last out ran
  exact transfer mi (fun sockets ready body => PreservesBuffers.writevExecute _ sockets ready body) ran

theorem execve : ReplyRow 59 := by
  apply dispatch (rfl : catalog.lookup 59 = some _)
  intro s mi raw answers cpu last out ran
  exact transfer mi (fun _ _ body valid => of_sub (ExecRows.execveExecute raw body) valid) ran

set_option maxHeartbeats 2500000 in
private theorem census (nr : BitVec 64) (member : nr.toNat ∈ gateReplyNumbers) : ReplyRow nr := by
  suffices ∀ n ∈ gateReplyNumbers, ReplyRow (BitVec.ofNat 64 n) by
    intro s raw answers cpu r mi ran
    exact this nr.toNat member mi (by simpa using ran)
  intro n mem
  simp only [gateReplyNumbers, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact @read
  · exact @write
  · exact @openFile
  · exact @closeFile
  · apply fixed rfl <;> decide
  · exact @mmap
  · apply fixed rfl <;> decide
  · apply fixed rfl <;> decide
  · apply fixed rfl <;> decide
  · apply fixed rfl <;> decide
  · exact @readv
  · exact @writev
  · exact @dup2
  · apply fixed rfl <;> decide
  · apply fixed rfl <;> decide
  · exact @connect
  · apply fixed rfl <;> decide
  · exact @execve
  · apply fixed rfl <;> decide
  · exact @kill
  · apply fixed rfl <;> decide
  · apply fixed rfl <;> decide
  · apply fixed rfl <;> decide
  · apply fixed rfl <;> decide
  · apply fixed rfl <;> decide
  · apply fixed rfl <;> decide
  · exact @exitGroup
  · exact @pipe2
  · apply fixed rfl <;> decide
  · apply fixed rfl <;> decide

theorem reply {s u : KernelState} {answers es} (mi : MachineInv s)
    (ran : Engine.step P s (.reply answers) = .next u es) (valid : PipeBuffersValid s.external) :
    PipeBuffersValid u.external := reply_of_rows census mi ran valid

/-- The buffer invariant propagates from the source of each gate decision. -/
theorem step {s u : KernelState} {d es} (mi : MachineInv s)
    (ran : Engine.step P s d = .next u es) (valid : PipeBuffersValid s.external) :
    PipeBuffersValid u.external := by
  cases d with
  | run _ => exact run mi ran valid
  | schedule _ => exact schedule mi ran valid
  | reply _ => exact reply mi ran valid
  | resume _ _ => exact resume mi ran valid
  | network _ _ => exact network ran valid
  | trigger _ _ => exact trigger ran valid
  | externalPipeEnd _ => external_pipe_end
  | reapExternal _ => exact reapExternal ran valid

/-- Every reached source with its carried machine facts has valid pipe buffers. -/
theorem of_source {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    PipeBuffersValid s.external :=
  SourceFacts.carried (X := fun _ s => PipeBuffersValid s.external)
    (fun _ loaded => boot loaded) (fun _ facts old ran => step facts.machine ran old) inv src

end ProvableZdr.Gate.Proof.ReadTail.PipeBuffersValid
