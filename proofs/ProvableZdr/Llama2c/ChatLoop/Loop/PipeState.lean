import ProvableZdr.Llama2c.ChatLoop.EncodeVisitReserve
import ProvableZdr.Llama2c.ChatLoop.Loop.Induction
import ProvableZdr.Llama2c.ChatLoop.Output.VisitTimers
import ProvableZdr.Llama2c.Musl.Stdio.ReadBuffered

namespace ProvableZdr.Llama2c.ChatLoop.Loop
open X86 X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Musl.Stdio Output

/-- At a loop visit the most recent user buffer can be the C string
    left by a failed read. The epoch starts at the last raw pipe reply. -/
structure PipeMemoryAt (l : Launch) (c : Context) (m : KernelData) (H : Mallocng.HeapState)
    (phase : ChatInputPhase) (epoch : KernelData) (user : List UInt8) : Prop
    extends Storage c m H (VisitTimers epoch) user where
  stdio : PipeStdioInv l (FileHeap.owns H) c.files {l.initial with external := m}
  input : ChatInputAt l {l.initial with external := m} phase
  userFit : user.length < 512
  task : CallsTaskEntry m c.tid

def pipeSpent (l : Launch) (m : KernelData) : Nat :=
  let s := {l.initial with external := m}
  pipeWritten l s + stdoutPending s + stderrPending s

abbrev PipeState (l : Launch) (c : Context) (pos : Nat) (v : Regs) (m : KernelData) :=
  State c pos v m (fun store => ∃ H phase epoch user, PipeMemoryAt l c store H phase epoch user) (pipeSpent l)

theorem PipeState.boundWord {l c pos v m} (state : PipeState l c pos v m) :
    Readable m (word v 4+44) 4 ∧ memLoad m (word v 4+44) 32 = 512 := by
  obtain ⟨H,phase,epoch,user,mem⟩ := state.memory
  rw [state.stack]
  have addr : Alloc.sp c.caller-8+BitVec.ofNat 64 52 = Alloc.sp c.caller+44 := by bv_omega
  exact ⟨addr ▸ mem.room.readAt 52 4 (by decide) (by decide),mem.steps⟩

/-- The tokenizer lives in the calling main frame. Its sorted pointer is
    384 bytes above main's pre-CALL stack pointer. -/
abbrev Context.sortedSlot (c : Context) : BitVec 64 := c.caller.rsp + 8 + 384

/-- The loop carries the reserve on the same heap that owns its token array. -/
structure ReservedPipeMemoryAt (l : Launch) (c : Context) (m : KernelData) (H : Mallocng.HeapState)
    (phase : ChatInputPhase) (epoch : KernelData) (user : List UInt8) (pos : Nat) : Prop
    extends PipeMemoryAt l c m H phase epoch user where
  facts : c.heapFacts m H
  reserve : encodeReserveAt c.sortedSlot pos m H

abbrev ReservedPipeState (l : Launch) (c : Context) (pos : Nat) (v : Regs) (m : KernelData) :=
  State c pos v m (fun store => ∃ H phase epoch user,
    ReservedPipeMemoryAt l c store H phase epoch user pos) (pipeSpent l)

theorem ReservedPipeState.plain {l c pos v m} (state : ReservedPipeState l c pos v m) :
    PipeState l c pos v m := by
  obtain ⟨H, phase, epoch, user, mem⟩ := state.memory
  exact { state with memory := ⟨H, phase, epoch, user, mem.toPipeMemoryAt⟩ }

end ProvableZdr.Llama2c.ChatLoop.Loop
