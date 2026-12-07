import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointFirstFread
import ProvableZdr.Llama2c.Musl.Stdio.FopenTimerSpec

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.read_checkpoint Musl.Stdio

/-- The physical outer fopen RET distinguishes the null diagnostic from
    the first header call. Both continuations use the caller's real stack. -/
theorem checkpointReaderAfterFopen {K : Knows} {L : Lifting Img.image K} {tid} {α : Type}
    (obs : KernelState → Decision → List α) (acc : List α) (stack : List (Frame KernelData))
    {a : Fopen.Context} {o t replies}
    (popped : ReturnThread Img.image (frames 1 0x401f8c stack) o t)
    (post : (Fopen.timerSpec tid).post a o replies) (retPc : a.caller.ret = 0x401f8c)
    (task : CallsTaskEntry o.store tid) {Q : List α → Thread KernelData → Prop} {b : Nat}
    (nullCase : word o.values 0 = 0 → ∀ w, RegistersKeptBut [19] o.values w →
      CallsSegment L tid obs Q b acc (block 25 (b25 Img.place_read_checkpoint) w o.store stack))
    (write : word o.values 0 ≠ 0 → Writable Img.code o.store (word o.values 4 - 8) 8)
    (read : word o.values 0 ≠ 0 → ∀ w args, RegistersKeptBut [19] o.values w → Fread1Args w args →
      Fread.Timer.RegularReady ⟨args,memStore o.store (word w 4 - 8) (0x401faf : BitVec 64)⟩)
    (next : word o.values 0 ≠ 0 → ∀ w args out rs, RegistersKeptBut [19] o.values w → Fread1Args w args →
      Fread.Timer.regularSpec.post ⟨args,memStore o.store (word w 4 - 8) (0x401faf : BitVec 64)⟩ out rs →
      CallsTaskEntry out.store tid → CallsSegment L tid obs Q b (acc ++ callsObserved obs rs)
        (block 3 (b3 Img.place_read_checkpoint) out.values out.store stack)) :
    CallsStep L tid obs Q (CallsSegment L tid obs Q) ((64 + 64 + (144*4+100) + (b+1))+1) acc t := by
  have tag := post.1.1.trans (congrArg (fun pc => some (⟨64,pc⟩ : Value)) retPc)
  apply CallsStep.step (popped.step.trans (retTo (i:=1) (body:=b1 Img.place_read_checkpoint) (by rfl) tag))
  by_cases z : word o.values 0 = 0
  · obtain ⟨w,step,regs⟩ := fopenNull o.values o.store stack z
    have path := StepsN.of_blockStep (F := ir Img.place_read_checkpoint) lookup step
    exact (CallsInvariant.steps (fun loc => loc "read_checkpoint" _ 1 _ lookup rfl) path (nullCase z w regs)).mono (by
      change max 1 ((counts 1).length - 0) + b ≤ _
      have h : max 1 ((counts 1).length - 0) ≤ 64 := by decide
      omega)
  · exact checkpointFirstFread obs acc stack z task (write z) (read z) (next z)

end ProvableZdr.Llama2c.ReadCheckpoint
