import ProvableZdr.Llama2c.Main.Cleanup.ClosePacket
import ProvableZdr.Llama2c.Main.Cleanup.CloseSafety

namespace ProvableZdr.Llama2c.Main.Cleanup.Close
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.Musl
open Spec Composition Composition.Concrete Composition.CallLegs Mallocng Mallocng.ScratchDepth.Interior

theorem replyFacts {l : Launch} {s dst y} {args : Syscalls.RawArguments}
    (before : Calls.AllocatorReplies.PhysicalFacts l s) (cur : s.external.current=some l.tid)
    (fd : (args.arg1.setWidth 32).toNat=3) (nk : NoKvm s.external)
    (regular : Musl.Stdio.DescriptorIs s.external (args.arg1.setWidth 32).toNat (.file l.ports.model))
    (out : CloseOutcome s.external args 0 dst) (back : PhaseChanged dst y.external l.tid)
    (user : BuildTokenizerSampler.UserOrSyscall y l.tid) :
    Calls.AllocatorReplies.PhysicalFacts l y ∧ y.external.sockets=s.external.sockets ∧ y.external.processes=s.external.processes := by
  obtain ⟨safe,pipe⟩ := rawSafePipe cur before.safe before.pipe fd nk regular out
  obtain ⟨current,tasks,spaces,backing⟩ := out.kept nk
  have tree := (close_outcome_resources nk out).2.1
  have same : Memory.space dst=Memory.space s.external := by
    unfold Memory.space KernelData.currentSpace? KernelData.currentTask? KernelData.task? KernelData.space?
    rw [current,tasks,spaces]
  have after_ : Calls.AllocatorReplies.PhysicalFacts l {s with external:=dst} := by
    refine ⟨safe,pipe,⟨same.symm ▸ before.space.regions,same.symm ▸ before.space.ordered,⟨?_,?_⟩⟩,?_⟩
    · intro p hp; change p<dst.backing.nextPage; rw [backing]; exact before.space.allocated.files _ (tree ▸ hp)
    · intro x p off at_; change p<dst.backing.nextPage; rw [backing]; exact before.space.allocated.mapped _ _ _ (same ▸ at_)
    · change Basic.Space.FilesApart dst
      simpa only [Basic.Space.FilesApart,same,tree] using before.apart
  have sockets := (descriptions nk regular out).sockets
  exact ⟨after_.phase (current.trans cur) back user,(congrArg KernelData.sockets back.eq_tasks).trans sockets,
    back.processes.trans (out.processes nk)⟩

/-- The accepted physical reply to regular close resumes the kernel's
    saved RIP. Both lifts use the same register capture at the continuation. -/
theorem enteredAfterReply {l c x a regs f b cont stack z u} (info : Packet l c x.machine a)
    (pending : PendingCall x l.tid f b cont stack regs)
    (go : (linuxUserVM Img.image Img.instrs.knows).step x (.reply a)=.next z [])
    (run : Running z l.tid u) :
    Thread.enter Img.image f cont (argsOf (Machine.ThreadContext.capture z.machine)) z.machine.external stack=some u := by
  obtain ⟨dst,record,out⟩ := info.returned
  obtain ⟨_,_,execute⟩ := raw_of_record pending record
  obtain ⟨task,e,found,phase,_,_,back⟩ := pending.entry
  have effect := (execute task e found phase).1
  have physical := (step_next go).1
  have quiet := info.ready.quiet.task pending.current found
  have noRestart := engine_reply_restart pending.current found phase quiet.filters effect rfl physical
  obtain ⟨cur,tasks,_,_⟩ := out.kept info.ready.kvm
  have destTask : dst.task? l.tid=some task := by simpa only [KernelData.task?,tasks] using found
  have complete := engine_reply_returns x.machine l.tid task task e e a _ 0 pending.current found phase quiet.filters effect rfl noRestart
    (cur.trans pending.current) destTask phase quiet.signals quiet.notify (quiet.noRseq.of_tasks tasks).areasKept
  rw [physical] at complete
  have machine := (Step.Result.next.inj complete).1
  have rip : (Machine.ThreadContext.capture z.machine).RIP=(e.complete 0).RIP := by rw [machine]; rfl
  exact settled_block pending go run (rip.symm ▸ (back 0).1)

theorem noPipe {l c s a e} (info : Packet l c s a) (h : PendingPipe l s e) : False := by
  obtain ⟨_,⟨_,_,⟨tid,ref,look,num,_⟩,_,_,_⟩,_⟩ := info.returned
  obtain rfl := Option.some.inj (ref.selected.symm.trans h.1)
  obtain ⟨t,found,phase⟩ := h.2.1
  obtain ⟨r,hit,_,entry⟩ := pendingSyscall?_of h.1 found phase
  cases Option.some.inj (look.symm.trans hit)
  rw [entry] at num
  have n : pipeNumber e=3 := congrArg BitVec.toNat ((syscallNumber_eq _).symm.trans num)
  have bad := h.2.2
  simp only [PipeCall,n] at bad
  rcases bad with ⟨bad|bad,_⟩|bad|bad <;> exact (by decide : ¬_) bad

end ProvableZdr.Llama2c.Main.Cleanup.Close
