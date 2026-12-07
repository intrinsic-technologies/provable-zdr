import ProvableZdr.Llama2c.ChatLoop.Output.WriterFields
import ProvableZdr.Llama2c.ChatLoop.Output.VisitTimers
import ProvableZdr.Llama2c.Musl.Stdio.PipeWrite.Calls

namespace ProvableZdr.Llama2c.ChatLoop.Output
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio WriteRequest

structure FileCall extends PipeWrite.Writer where
  epoch : KernelData

def FileCall.inner (a : FileCall) (c : Call) : PipeWrite.Writer := {a.toWriter with caller:=c}

/-- The FILE caller resumes with the callback's actual ABI, memory frame and timer epoch. -/
structure WriterBoundary (c : Call) (kernel : KernelData) (o : CFG.Output Value KernelData Reg.count)
    (stackWrites : List Range := footprint c) (fieldWrites : List Range := preciseWrites c) : Prop where
  abi : c.Returns o
  space : Memory.space o.store = Memory.space c.mem
  saved : ∀ (p : Ptr) (n : Nat), p.toNat+n/8 ≤ Memory.userLimit →
    (∀ w ∈ stackWrites, Apart c.mem p (n/8) w.1 w.2) → memLoad o.store p n = memLoad c.mem p n
  fields : ∀ (p : Ptr) (n : Nat), p.toNat+n/8 ≤ Memory.userLimit →
    (∀ w ∈ fieldWrites, Apart c.mem p (n/8) w.1 w.2) → memLoad o.store p n = memLoad c.mem p n
  timers : ∀ {epoch}, VisitTimers epoch c.mem → VisitTimers kernel o.store

theorem WriterBoundary.ofPost {c fd id tid before raw kernel resumed v mid}
    (post : PipeWrite.Post c fd id tid before raw kernel resumed v mid) (scratch : Scratch c) :
    WriterBoundary c kernel mid := by
  have keep := post.keeps scratch
  exact ⟨post.returned.abi,keep.1,keep.2,writerPreciseFields post scratch,
    fun timers => (timers.writerReturn post).2⟩

theorem WriterBoundary.afterTimers {c kernel mid k} (h : WriterBoundary c kernel mid)
    (elapsed : TimersExpired mid.store k) : WriterBoundary c kernel {mid with store:=k} := by
  have same (p : Ptr) (n : Nat) : memLoad k p n=memLoad mid.store p n :=
    Musl.memLoad_of_memory elapsed.memory.1 elapsed.memory.2.1 p n
  exact ⟨h.abi,(congrArg (·.getD {}) elapsed.memory.1).trans h.space,
    fun p n lo apart => (same p n).trans (h.saved p n lo apart),
    fun p n lo apart => (same p n).trans (h.fields p n lo apart),
    fun h₀ => (h.timers h₀).afterExpiry elapsed⟩

theorem writerBoundaryAtReturn {a o rs} (result : PipeWrite.pipeWriteSpec.post a o rs)
    (scratch : Scratch a.caller) : ∃ before answers raw kernel,
      rs=[(before,.reply answers)] ∧ PipeWrite.WriteAnswer before answers raw kernel ∧
      WriterBoundary a.caller kernel o := by
  obtain ⟨before,answers,raw,k,resumed,v,mid,log,post,called,regs,elapsed,_⟩ := result
  refine ⟨before,answers,raw,k,log,called,?_⟩
  rw [regs]
  exact (WriterBoundary.ofPost post scratch).afterTimers elapsed

end ProvableZdr.Llama2c.ChatLoop.Output
