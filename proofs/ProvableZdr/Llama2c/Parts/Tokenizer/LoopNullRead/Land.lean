import ProvableZdr.Mallocng.ScratchDepth.Interior.GenericWalk

/-! A returning reply lands at the continuation block.

`reply_landing` allows a signal-handler landing when the resumed RIP is
neither the continuation nor the syscall block. A returning call resumes at
the entry's completed context, whose RIP is the continuation's address, so
the thread enters the continuation block. -/

namespace ProvableZdr.Llama2c.Parts.Tokenizer.LoopNullRead

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Mallocng.ScratchDepth.Interior

/-- With the resumed RIP at the continuation's address, the running thread
    after a reply entered the continuation block over the call's frames. -/
theorem landing_cont {img : Image KernelData} {K : Knows} {x z : State img}
    {tid f site cont stack regs a u}
    (call : PendingCall x tid f site cont stack regs)
    (go : (linuxUserVM img K).step x (.reply a) = .next z []) (run : Running z tid u)
    (rip : img.blockAddr f cont = some (Machine.ThreadContext.capture z.machine).RIP) :
    Thread.enter img f cont (argsOf (Machine.ThreadContext.capture z.machine)) z.machine.external stack =
      some u := by
  have after := (step_next go).2
  change settle img K x.machine.external z.machine (born x z.machine) = some z.positions at after
  have chosen := (settle_some after).1 tid
  obtain ⟨task, found, user⟩ := run.user
  simp only [born, call.position, settleTask, found, user, userContext?, run.current, ite_true,
    run.position] at chosen
  split at chosen <;> try contradiction
  simp only [Position.resume, Resume.settle] at chosen
  rw [if_pos rip] at chosen
  simpa using chosen

/-- A returning reply resumes at the continuation block's address. -/
theorem reply_rip {img : Image KernelData} {x : State img} {m : KernelState}
    {tid f site cont stack regs answers}
    (pend : PendingCall x tid f site cont stack regs)
    (facts : CallFacts x.machine.external)
    (physical : Engine.step Machine.Profile.platform x.machine (.reply answers) = .next m [])
    (ran : ∀ task e, x.machine.external.task? tid = some task → task.phase = .syscall e →
      ∃ val dest,
        Syscalls.execute x.machine.external (e.context.get .rax &&& 0xffffffff)
          (Engine.syscallArguments e.context) answers profileCpu = .ok ⟨.returns val, dest, []⟩ ∧
        dest.current = x.machine.external.current ∧
        dest.tasks = x.machine.external.tasks ∧
        dest.processes = x.machine.external.processes ∧
        NoKvm dest ∧
        ∀ id, dest.socket? id = none) :
    img.blockAddr f cont = some (Machine.ThreadContext.capture m).RIP := by
  obtain ⟨task, e, found, phase, _, _, hcont⟩ := pend.entry
  obtain ⟨val, dest, execute, hcur, htasks, hprocs, hkvm, hsocks⟩ := ran task e found phase
  have q := facts.quiet.task pend.current found
  have rawFound : dest.task? tid = some task := by
    simpa only [KernelData.task?, htasks] using found
  have noRestart := engine_reply_restart pend.current found phase q.filters execute rfl physical
  have actual := engine_reply_returns x.machine tid task task e e answers _ val
    pend.current found phase q.filters execute rfl noRestart (hcur.trans pend.current) rawFound phase
    q.signals q.notify (q.noRseq.of_tasks htasks).areasKept
  rw [physical] at actual
  have machine := (Step.Result.next.inj actual).1
  have back : Machine.ThreadContext.capture m = e.complete val := by
    rw [machine]; rfl
  rw [back]
  exact (hcont val).1

/-- A reply whose call returns with the tasks, processes and sockets kept
    preserves RSP and `CallFacts`, and lands at the continuation block. -/
theorem reply_lands {img : Image KernelData} {K : Knows} {x z : State img}
    {tid f site cont stack regs answers u}
    (pend : PendingCall x tid f site cont stack regs)
    (facts : CallFacts x.machine.external)
    (go : (linuxUserVM img K).step x (.reply answers) = .next z [])
    (run : Running z tid u)
    (ran : ∀ task e, x.machine.external.task? tid = some task → task.phase = .syscall e →
      ∃ val dest,
        Syscalls.execute x.machine.external (e.context.get .rax &&& 0xffffffff)
          (Engine.syscallArguments e.context) answers profileCpu = .ok ⟨.returns val, dest, []⟩ ∧
        dest.current = x.machine.external.current ∧
        dest.tasks = x.machine.external.tasks ∧
        dest.processes = x.machine.external.processes ∧
        NoKvm dest ∧
        ∀ id, dest.socket? id = none) :
    rsp z.machine = rsp x.machine ∧ CallFacts z.machine.external ∧
      Thread.enter img f cont (argsOf (Machine.ThreadContext.capture z.machine)) z.machine.external stack =
        some u := by
  obtain ⟨sameRsp, env⟩ := reply_rsp_and_facts_of_keptTasks pend facts go ran
  exact ⟨sameRsp, env, landing_cont pend go run (reply_rip pend facts (step_next go).1 ran)⟩

end ProvableZdr.Llama2c.Parts.Tokenizer.LoopNullRead
