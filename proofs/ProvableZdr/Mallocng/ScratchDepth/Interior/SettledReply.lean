import ProvableZdr.Mallocng.ScratchDepth.Interior.Boundary
import ProvableZdr.Mallocng.ScratchDepth.Interior.RawFrame

namespace ProvableZdr.Mallocng.ScratchDepth.Interior
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUser.Machine
open LinuxUserProofs LinuxUserProofs.VM

variable {img : Image KernelData} {K : Knows} {x z : State img}

/-- Read the running thread chosen by the accepted physical reply's VM
    settle operation when the completed RIP is its declared continuation. -/
theorem settled_block {tid f site cont stack regs inputs t}
    (pend : PendingCall x tid f site cont stack regs) (go : (linuxUserVM img K).step x (.reply inputs) = .next z [])
    (run : Running z tid t) (rip : img.blockAddr f cont = some (ThreadContext.capture z.machine).RIP) :
    Thread.enter img f cont (argsOf (ThreadContext.capture z.machine)) z.machine.external stack = some t := by
  have after := (step_next go).2
  change settle img K x.machine.external z.machine (born x z.machine) = some z.positions at after
  have chosen := (settle_some after).1 tid
  obtain ⟨task,found,user⟩ := run.user
  simp only [born,pend.position,settleTask,found,user,userContext?,run.current,ite_true,run.position] at chosen
  split at chosen
  · simp only [Position.resume,Resume.settle,rip,ite_true] at chosen
    cases eqn : Thread.enter img f cont (argsOf (ThreadContext.capture z.machine)) z.machine.external stack with
    | none => rw [eqn] at chosen; contradiction
    | some actual => rw [eqn] at chosen; cases chosen; rfl
  · contradiction

/-- The raw syscall and its `MadeCall` record refer to the syscall entry
    held by this task, including when its pending state has seen expiry. -/
theorem raw_of_record {tid f site cont stack regs num check val dest answers}
    (pend : PendingCall x tid f site cont stack regs)
    (h : Musl.CallReplied x.machine (.reply answers) num check val dest) :
    ∃ raw, check raw ∧ ∀ task e, x.machine.external.task? tid = some task → task.phase = .syscall e →
      Syscalls.execute x.machine.external (e.context.get .rax &&& 0xffffffff)
        (Engine.syscallArguments e.context) answers profileCpu = .ok ⟨.returns val,dest,[]⟩ ∧
      Syscalls.execute x.machine.external num raw answers profileCpu = .ok ⟨.returns val,dest,[]⟩ := by
  obtain ⟨raw,property,⟨tid',ref,lookup,n,a⟩,answers',eqn,ran⟩ := h
  cases eqn
  obtain rfl := Option.some.inj (pend.current.symm.trans ref.selected)
  refine ⟨raw,property,?_⟩
  intro task e found phase
  obtain ⟨r,look,_,entry⟩ := pendingSyscall?_of pend.current found phase
  obtain rfl := Option.some.inj (look.symm.trans lookup)
  rw [entry,syscallNumber_eq] at n
  rw [entry] at a
  exact ⟨by rw [n,a]; exact ran, ran⟩

/-- Recover the exact continuation, the unchanged physical RSP, and the
    actual return-to-user phase from a memory syscall's accepted result. -/
theorem settled_memory {tid f site cont stack regs answers t val dest}
    (pend : PendingCall x tid f site cont stack regs) (go : (linuxUserVM img K).step x (.reply answers) = .next z [])
    (run : Running z tid t) (quiet : CurrentQuiet x.machine.external)
    (ran : ∀ task e, x.machine.external.task? tid = some task → task.phase = .syscall e →
      Syscalls.execute x.machine.external (e.context.get .rax &&& 0xffffffff)
        (Engine.syscallArguments e.context) answers profileCpu = .ok ⟨.returns val,dest,[]⟩)
    (frame : MemoryOnly x.machine.external dest) :
    (∃ scope, Thread.enter img f cont scope z.machine.external stack = some t) ∧
      rsp z.machine = rsp x.machine ∧ PhaseChanged dest z.machine.external tid := by
  obtain ⟨task,e,found,phase,_,_,back⟩ := pend.entry
  have execute := ran task e found phase
  have held := (pend.held task e found phase).1
  have q := quiet.task pend.current found
  have physical := (step_next go).1
  have noRestart := engine_reply_restart pend.current found phase q.filters execute rfl physical
  have tasks := frame.fields.2.1
  have rawFound : dest.task? tid = some task := by simpa only [KernelData.task?,tasks] using found
  have actual := engine_reply_returns x.machine tid task task e e answers _ val pend.current found phase q.filters
    execute rfl noRestart (frame.fields.1.trans pend.current) rawFound phase q.signals q.notify (q.noRseq.of_tasks tasks).areasKept
  rw [physical] at actual
  have machine := Step.Result.next.inj actual |>.1
  have pc : (ThreadContext.capture z.machine).RIP = (e.complete val).RIP := by rw [machine]; rfl
  refine ⟨⟨_,settled_block pend go run (pc.symm ▸ (back val).1)⟩,?_,?_⟩
  · have depth := (AtDepth.start x.machine).reply held val (dest.setTask tid {task with phase := .user})
    rw [machine]; simpa using depth.address
  · refine ⟨task,.user,rawFound,by simp [Task.heldWait,phase],rfl,?_⟩
    rw [machine]; rfl

end ProvableZdr.Mallocng.ScratchDepth.Interior
