import ProvableZdr.Llama2c.ChatLoop.Output.FirstPrefix

namespace ProvableZdr.Llama2c.ChatLoop.Output.FirstProbe
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Musl.Stdio StdoutWrite PipeWrite

/-- The first-use callback keeps its stdout port and timer epoch at each
    physical caller-selected FILE invocation. -/
def Context.atCall (a : Context) (c : Call) : Context := {a with caller:=c}

/-- Recover the caller's words across installation of the callback, the ioctl
    and the nested writev. The inner writer has its own, lower stack pointer. -/
theorem boundary {a o rs} (room : Room a) (post : spec.post a o rs) :
    ∃ probeBefore m inner writeBefore answers raw kernel,
      Probed a probeBefore m ∧ ProbeAnswer a.caller probeBefore ∧
      Child a.caller Syscalls.Errno.ENOTTY.result m inner ∧
      (writeBefore,.reply answers) ∈ rs ∧ WriteAnswer writeBefore answers raw kernel ∧
      WriterBoundary a.caller kernel o (writes a.caller ++ WriteRequest.footprint inner)
        (writes a.caller ++ WriteRequest.preciseWrites inner) := by
  obtain ⟨abi,_,before,m,inner,mid,tail,kernel,rfl,accepted,io,child,called,_,last,timers,
    writeBefore,answers,raw,rfl,answer⟩ := post
  have prefix_ := io.prefix child
  obtain ⟨ready,_⟩ := room.child before m io inner child
  obtain ⟨_,_,_,_,_,_,writer⟩ := writerBoundaryAtReturn called ready.scratch
  have restore (ranges : List Range) (p : Ptr) (n : Nat) (low : p.toNat+n/8 ≤ Memory.userLimit)
      (away : ∀ w ∈ writes a.caller ++ ranges, Apart a.caller.mem p (n/8) w.1 w.2)
      (load : (∀ w ∈ ranges, Apart inner.mem p (n/8) w.1 w.2) → memLoad mid.store p n=memLoad inner.mem p n) :
      memLoad o.store p n=memLoad a.caller.mem p n := by
    have original := prefix_.load p n low (fun w hw => away w (List.mem_append_left _ hw))
    exact (Musl.memLoad_of_memory last.memory.1 last.memory.2.1 p n).trans
      ((load fun w hw => Apart.of_space' prefix_.space (away w (List.mem_append_right _ hw))).trans original)
  refine ⟨before,m,inner,writeBefore,answers,raw,kernel,io,accepted,child,by simp,answer,abi,?_,?_,?_,fun _ => timers⟩
  · exact (congrArg (·.getD {}) last.memory.1).trans (writer.space.trans prefix_.space)
  · exact fun p n low away => restore _ p n low away (writer.saved p n low)
  · exact fun p n low away => restore _ p n low away (writer.fields p n low)

end ProvableZdr.Llama2c.ChatLoop.Output.FirstProbe
