import ProvableZdr.Llama2c.ChatLoop.Output.PipeWriterWindow
import ProvableZdr.Llama2c.ChatLoop.Loop.PipeState
import ProvableZdr.Llama2c.Musl.Stdio.WriteReset
import ProvableZdr.Llama2c.Musl.Stdio.WriteInvKernel

namespace ProvableZdr.Llama2c.ChatLoop.Output

open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio WriteRequest Composition Spec.Llama2c

/-- The native callback clears stdout's pending window on success and on error.
    Bytes already in that window were charged before the callback. -/
theorem stdoutWriterCost {l : Launch} {c s raw kernel resumed v o}
    (post : PipeWrite.Post c 1 l.ports.sink l.tid s raw kernel resumed v o)
    (scratch : Scratch c) (target : file c=stdout) (rep : FileRep c.mem (file c) .stdout)
    (access : FileAccess c.mem (file c))
    (other : ∀ off, off=40 ∨ off=56 → ∀ r∈preciseWrites c, Apart c.mem (stderr+BitVec.ofNat 64 off) 8 r.1 r.2) :
    Loop.pipeSpent l o.store ≤ Loop.pipeSpent l c.mem + (count c).toNat := by
  obtain ⟨mid,frame,_,_,eq⟩ := post.returned.store
  have space := frame.space.trans (post.returned.frame.space.symm.trans (post.keeps scratch).1)
  have acc := fileAccessOfSpace access space
  have drained : field o.store (file c) 40 64=field o.store (file c) 56 64 := by
    rw [eq]; split
    · exact (failedReset acc).pos.trans (failedReset acc).base.symm
    · exact (completedReset acc).pos.trans (completedReset acc).base.symm
  have paid : Musl.Stdio.pending o.store stdout = 0 := by
    rw [←target,Musl.Stdio.pending,drained,Nat.sub_self]
  have err (off : Nat) (which : off=40 ∨ off=56) : field o.store stderr off 64=field c.mem stderr off 64 :=
    writerPreciseFields post scratch _ _ (by rcases which with rfl|rfl <;> decide) (other off which)
  have stable : Musl.Stdio.pending o.store stderr = Musl.Stdio.pending c.mem stderr := by
    unfold Musl.Stdio.pending
    rw [err 40 (.inl rfl),err 56 (.inr rfl)]
  have size : byteCount c = Musl.Stdio.pending c.mem stdout + (count c).toNat := by
    rw [byteCount,bufferedCount rep,target]
  change (pipeBytes {l.initial with external := o.store} l.ports.sink).length + Musl.Stdio.pending o.store stdout +
    Musl.Stdio.pending o.store stderr ≤ (pipeBytes {l.initial with external := c.mem} l.ports.sink).length +
    Musl.Stdio.pending c.mem stdout + Musl.Stdio.pending c.mem stderr + (count c).toNat
  rw [paid,stable]
  rcases (writerQueues post).2 with kept|sent
  · rw [kept]; omega
  · rw [sent,List.length_append,outputLength,size]; omega

end ProvableZdr.Llama2c.ChatLoop.Output
