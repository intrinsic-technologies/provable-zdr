import ProvableZdr.Llama2c.Musl.Stdio.PipeWrite.Calls
import ProvableZdr.Llama2c.Basic.Contracts
import ProvableZdr.Llama2c.ChatLoop.Output.GuideReturn
import ProvableZdr.Llama2c.ChatLoop.Output.PipeWriterCost

namespace ProvableZdr.Llama2c.ChatLoop.Output

open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio WriteRequest Composition
open PipeWrite

/-- Restore the prompt and the timer epoch at the exported writer's *actual*
    return, including expiries after the last FILE store. The charge includes
    only the fresh bytes supplied to this invocation. -/
theorem writerAtReturn {l : Launch} {c sp epoch o rs remaining}
    (result : pipeWriteSpec.post ⟨c,1,l.ports.sink,sp,l.tid⟩ o rs)
    (input : PipeInputWindow l {l.initial with external:=c.mem} remaining)
    (timers : VisitTimers epoch c.mem) (scratch : Scratch c) (target : file c=stdout)
    (fileRep : FileRep c.mem (file c) .stdout) (access : FileAccess c.mem (file c))
    (cursors : ∀ off, off=8 ∨ off=16 → ∀ r ∈ preciseWrites c,
      Apart c.mem (stdin+BitVec.ofNat 64 off) 8 r.1 r.2)
    (buffer : ∀ i, (field c.mem stdin 8 64).toNat+i < (field c.mem stdin 16 64).toNat →
      ∀ r ∈ preciseWrites c, Apart c.mem (field c.mem stdin 8 64+BitVec.ofNat 64 i) 1 r.1 r.2)
    (other : ∀ off, off=40 ∨ off=56 → ∀ r∈preciseWrites c, Apart c.mem (stderr+BitVec.ofNat 64 off) 8 r.1 r.2) :
    c.Returns o ∧ PipeInputWindow l {l.initial with external:=o.store} remaining ∧
      Loop.pipeSpent l o.store ≤ Loop.pipeSpent l c.mem + (count c).toNat ∧
      ∃ before answers raw k resumed v mid, rs=[(before,.reply answers)] ∧
        Post c 1 l.ports.sink l.tid before raw k resumed v mid ∧ WriteAnswer before answers raw k ∧
        o.values[22]=c.args[22] ∧ VisitTimers k o.store := by
  obtain ⟨before,answers,raw,k,resumed,v,mid,log,post,answered,regs,elapsed,df⟩ := result
  refine ⟨?_,Guide.windowAfterTimers elapsed (writerInputWindow post scratch input cursors buffer),?_,
    before,answers,raw,k,resumed,v,mid,log,post,answered,df,((timers.writerReturn post).2.afterExpiry elapsed)⟩
  · rw [regs]; exact post.returned.abi
  · rw [Guide.spentAfterTimers l elapsed]; exact stdoutWriterCost post scratch target fileRep access other

/-- Each record names the task that issued this physical SYS_writev. -/
theorem writerHistory {c o rs} (result : pipeWriteSpec.post c o rs) :
    ∀ r ∈ rs, replyRule r := by
  obtain ⟨before,answers,_,_,_,_,_,rfl,_,⟨args,made,allowed,_⟩,_⟩ := result
  intro r hr
  obtain rfl := List.mem_singleton.mp hr
  intro p hp
  change p ∈ ((Ladder.completedSyscall Spec.P before answers).map (before,·)).toList at hp
  obtain ⟨call,record,rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp hp)
  obtain ⟨current,number,arguments⟩ := Mallocng.record_of_made made record
  refine ⟨current,rfl,?_,?_⟩
  · change Spec.Llama2c.ttyArgsOk call.number call.arguments=true
    rw [number,arguments]; exact allowed
  · intro open_
    exact absurd (number ▸ open_) (by decide)

theorem writerReturnFrame {c o rs} (result : pipeWriteSpec.post c o rs) (scratch : Scratch c.caller) :
    Memory.space o.store = Memory.space c.caller.mem ∧
      ∀ addr n, addr.toNat+n/8 ≤ Memory.userLimit →
        (∀ w ∈ preciseWrites c.caller, Apart c.caller.mem addr (n/8) w.1 w.2) →
        memLoad o.store addr n=memLoad c.caller.mem addr n := by
  obtain ⟨before,answers,raw,k,resumed,v,mid,log,post,_,_,elapsed,_⟩ := result
  refine ⟨(congrArg (·.getD {}) elapsed.memory.1).trans (post.keeps scratch).1,?_⟩
  intro addr n low apart
  have same {i j : KernelData} (time : TimersExpired i j) : memLoad j addr n=memLoad i addr n := by
    induction time with
    | refl => rfl
    | expire _ _ _ _ _ ih => exact ih
  exact (same elapsed).trans (writerPreciseFields post scratch addr n low apart)

end ProvableZdr.Llama2c.ChatLoop.Output
