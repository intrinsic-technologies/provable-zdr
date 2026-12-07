import LinuxUserProofs.VM.Frames
import ProvableZdr.Mallocng.ScratchDepth.Interior.ActualReply

namespace ProvableZdr.Mallocng.ScratchDepth.Interior
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM

variable {img : Image KernelData} {G : Image.Instrs engineMachine img}

/-- The callee's own frames satisfy the boundary relation independently of its callers. -/
private theorem shortStack {ret frames outer}
    (ok : X86Proofs.VM.StackOk img 0 ret (frames ++ outer)) : X86Proofs.VM.StackOk img 0 ret frames := by
  induction frames generalizing ret with
  | nil => exact .nil (by simp [maskLe])
  | cons frame rest ih =>
    cases frame with
    | call f k guard => cases ok with | call entry pc live prior => exact .call entry pc live (ih prior)
    | restorer => cases ok with | restorer args prior => exact .restorer args (ih prior)
    | signal r => cases ok with | signal valid prior => exact .signal valid (ih prior)

/-- The same physical pending syscall admits a lifted continuation with the
    external caller frames removed. Its syscall record and registers are unchanged. -/
theorem shortCall {x tid args F f site cont frames outer P regs k}
    (call : CallAt G.lifting tid args F f site cont (frames ++ outer) P x regs k) :
    ∃ z, z.machine = x.machine ∧ CallAt G.lifting tid args F f site cont frames P z regs k := by
  have resume := (call.agrees.tasks tid _ call.pending.position).resumeOk
  cases resume with
  | block stack signals =>
    obtain ⟨e,entry,ok⟩ := stack
    have valid : LinuxUserProofs.VM.ResumeOk G.lifting (.block f site cont frames) :=
      .block ⟨e,entry,shortStack ok⟩ (fun r mem => signals r (List.mem_append_left outer mem))
    refine ⟨⟨x.machine, setPosition x.positions tid (some (.kernel (.block f site cont frames)))⟩,rfl,call.agrees.withResume call.pending.position valid,?_,call.number,call.live,call.alone,call.ready,call.phase⟩
    exact ⟨call.pending.current,setPosition_same _ _ _,call.pending.entry,call.pending.held⟩

/-- At an entered block the captured machine RIP names that exact continuation. -/
theorem enteredRip {x : State img} {tid f b scope k frames t}
    (ag : Agrees G.lifting x) (run : Running x tid t) (en : Thread.enter img f b scope k frames = some t) :
    img.blockAddr f b = some (Machine.ThreadContext.capture x.machine).RIP := by
  obtain ⟨_,_,_,_,rfl⟩ := Thread.enter_eq_some en
  obtain ⟨e,found,rip⟩ := (running_relation ag run).boundary.rip
  rw [Image.blockAddr_of_entry found]
  exact congrArg some rip.symm

/-- Two lifts of a completed memory syscall over the same machine enter with
    the same captured registers and store, differing exactly in the outer frames. -/
theorem settled_frames {shortBefore fullBefore shortAfter fullAfter : State img}
    {inputs tid f site cont frames outer sv fv src dst scope}
    (short : PendingCall shortBefore tid f site cont frames sv)
    (full : PendingCall fullBefore tid f site cont (frames ++ outer) fv)
    (sgo : (linuxUserVM img G.knows).step shortBefore (.reply inputs) = .next shortAfter [])
    (fgo : (linuxUserVM img G.knows).step fullBefore (.reply inputs) = .next fullAfter [])
    (before : shortBefore.machine = fullBefore.machine)
    (ag : Agrees G.lifting shortAfter) (sr : Running shortAfter tid src) (fr : Running fullAfter tid dst)
    (en : Thread.enter img f cont scope shortAfter.machine.external frames = some src) :
    dst = src.withStack (src.stack ++ outer) := by
  have same := (step_next sgo).1
  rw [before,(step_next fgo).1] at same
  obtain ⟨machine,_⟩ := Step.Result.next.inj same
  have rip := enteredRip ag sr en
  have ts := settled_block short sgo sr rip
  have tf := settled_block full fgo fr (machine.symm ▸ rip)
  rw [machine] at tf
  obtain ⟨_,_,hF,hb,rfl⟩ := Thread.enter_eq_some ts
  rw [Thread.enter_of_blocks hF hb] at tf
  exact (Option.some.inj tf).symm

end ProvableZdr.Mallocng.ScratchDepth.Interior
