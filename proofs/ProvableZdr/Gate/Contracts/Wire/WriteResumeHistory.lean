import ProvableZdr.Gate.Contracts.Wire.SendRetryShutdown
import ProvableZdr.Gate.Contracts.Wire.WriteResumeAnswer
import ProvableZdr.Gate.Contracts.Wire.WriteResumeReturn

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUser.Syscalls LinuxUserProofs

/-- On a reply that does not start with `.interrupt`, `resumeStep` reads nothing in its
interrupt decision (`readIfNext .interrupt`, lean-x86). -/
private theorem readIfNext_other (ctx : Context) (other : ¬ctx.answers.head? = some Answer.interrupt) :
    readIfNext Answer.interrupt ctx = .ok (false, ctx) := by
  have differs : (ctx.answers.head? != some Answer.interrupt) = true := by simpa using other
  simp only [readIfNext, peekAnswer?, differs, bind, StateT.bind, get, getThe, MonadStateOf.get,
    StateT.get, pure, StateT.pure, Except.bind, Except.pure, ↓reduceIte]

/-- A restart return from an ordinary send cannot be accepted with PID 1's
empty signal queue. The rejection precedes parking and releasing the wait. -/
theorem write_resume_no_restart {k : KernelData} {task entry it answers cpu value rest sockets events r}
    (found : k.task? pid1 = some task) (blocked : task.phase = .blocked entry (.socket (.vsock (.send it))))
    (away : k.current ≠ some pid1) (quiet : task.signalPending = false)
    (transfer : (Socket.Vsock.resumeTransfer it true false).run ⟨resumeKernel k task entry,answers,[],some [],cpu⟩ =
      .ok (.returns value,⟨{resumeKernel k task entry with sockets},rest,events,some [],cpu⟩))
    (run : Syscalls.run k answers (Syscalls.resume pid1) cpu = .ok r) : Errno.restartCode? value = none := by
  cases code : Errno.restartCode? value with
  | none => rfl
  | some restart =>
    have normal := write_resume_ordinary found blocked away quiet run
    let raw : KernelData := {resumeKernel k task entry with sockets}
    have active : raw.currentTask? = some {task with phase := .syscall entry} := by
      change (resumeKernel k task entry).task? pid1 = _
      simp [resumeKernel,task?_setTask]
    have op : waitOperations pid1 task entry (.socket (.vsock (.send it))) =
        ⟨.asCurrent (Socket.Vsock.resumeTransfer it true false),some (Socket.Vsock.resumeTransfer it true true),true⟩ := rfl
    change Socket.Vsock.resumeTransfer it true false ⟨resumeKernel k task entry,answers,[],some [],cpu⟩ =
      .ok (.returns value,⟨raw,rest,events,some [],cpu⟩) at transfer
    simp only [resumeKernel] at transfer
    let reason := Stop.invariant "a resumed call returns a restart code with no signal pending"
    have reject : resumeStep pid1 ⟨k,answers,[],some [],cpu⟩ = .error reason := by
      simp [resumeStep,found,blocked,away,op,setKernel,readIfNext_other ⟨k,answers,[],some [],cpu⟩ normal,getCurrentTask,
        active,quiet,code,get,getThe,MonadStateOf.get,StateT.get,pure,StateT.pure,bind,StateT.bind,
        Except.bind,Except.pure,modify,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet,transfer]
      rfl
    have refused := resume_non_growth_stop (stop := reason) found (by intro _ _ _ _ impossible; dsimp only [reason] at impossible; cases impossible) reject
    rw [refused] at run
    contradiction

/-- An accepted return of the resumed scalar send gives the parked RET and
the complete kernel-update history, including for a short/error return. -/
theorem resumed_write_return_history {h s w answers u es c pre issued old ch f next b j task entry it value rest sockets events}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (p : PendingSend installed h ⟨s,.resume pid1 answers,u,es⟩ c w pre issued old ch f next b j)
    (step : Engine.step P s (.resume pid1 answers) = .next u es)
    (archived : ∃ z ∈ h.drop (pre.length+1), wireSyscallEntry issued z = true)
    (found : s.external.task? pid1 = some task) (blocked : task.phase = .blocked entry (.socket (.vsock (.send it))))
    (number : (Engine.syscallNumber entry.context).toNat = 1) (retained : WriteWaitDescriptorRetained)
    (transfer : (Socket.Vsock.send it).run ⟨resumeKernel s.external task entry,answers,[],some [],Engine.cpuInfo P⟩ =
      .ok (.returns value,⟨{resumeKernel s.external task entry with sockets},rest,events,some [],Engine.cpuInfo P⟩)) :
    rest = [] ∧ WriteReturnHistory h pre issued ⟨s,.resume pid1 answers,u,es⟩ value events := by
  obtain ⟨r,run,_⟩ := Attempt.resume_step_run step
  obtain ⟨_,procs⟩ := mi.procs
  obtain ⟨away,ret⟩ := Contracts.Reply.blocked_write_position mi.pid1Ctx procs.tasks found blocked number
  have quiet := inv.endpoint.pid1Quiet.not_pending found
  have handler := (quiet_resume_send s.external task entry it answers (Engine.cpuInfo P) quiet).trans transfer
  have normal := write_resume_ordinary found blocked away quiet run
  have finish := write_resume_no_restart found blocked away quiet handler run
  have ordinary : (value == Errno.ERESTART_RESTARTBLOCK.result) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro eq
    exact (by decide : Errno.restartCode? Errno.ERESTART_RESTARTBLOCK.result ≠ none) (eq ▸ finish)
  obtain ⟨empty,result⟩ := resume_write_return_result inv.endpoint.noKvm found blocked away normal finish ordinary
    (retained inv mi p found blocked) handler run
  subst r
  let final := parkedWriter s.external task entry value sockets
  have endTask : final.task? pid1 = some {task with phase := .parked (entry.complete value)} := by
    simp [final,parkedWriter,task?_setTask]
  have returned : ReturningHandler s 0x400170 value events (.resume pid1 answers) := .resume run away endTask rfl ret rfl
  have kernel : PacketKernelUpdate s u := by
    refine ⟨task,.parked (entry.complete value),s.external.current,sockets,found,rfl,?_⟩
    rw [(accepted_resume_state run step).1]
    rfl
  exact ⟨empty,.resume (by intro _ impossible; cases impossible) returned kernel archived⟩

end ProvableZdr.Gate.Contracts.Wire
