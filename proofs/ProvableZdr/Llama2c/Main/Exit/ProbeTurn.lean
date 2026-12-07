import ProvableZdr.Llama2c.Main.Exit.WriterSpans
import ProvableZdr.Llama2c.Main.Exit.StdoutProbe

namespace ProvableZdr.Llama2c.Main.Exit
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM
open Img Spec Spec.Llama2c Composition Composition.CallLegs Musl.Stdio WriterCorridors
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000

/-- The empty recording for the actual pipe winsize probe completes fd 1
    with ENOTTY. The file-system image and all descriptors survive. -/
theorem probeRecord {l : Launch} {s task e} (ready : TravelReady l s) {used} (kernel : StreamKernel l used s)
    (current : s.external.current=some l.tid) (found : s.external.task? l.tid=some task) (phase : task.phase=.syscall e)
    (num : e.context.get .rax &&& 0xffffffff=16) (fd : (Engine.syscallArguments e.context).arg1=1)
    (cmd : (Engine.syscallArguments e.context).arg2=TIOCGWINSZ) :
    let t := returned s e Errno.ENOTTY.result (s.external.setTask l.tid {task with phase:=.user})
    Engine.step P s (.reply [])=.next t [] ∧ Safe l.initial t l.tid l.ports ∧ Observed l s (.reply []) := by
  intro t
  have exec cpu : Syscalls.execute s.external (e.context.get .rax &&& 0xffffffff) (Engine.syscallArguments e.context)
      [] cpu=.ok ⟨.returns Errno.ENOTTY.result,s.external,[]⟩ := by
    rw [num]; exact stdoutProbeDispatch current kernel.pipes.stdout kernel.quiet.2 _ fd cmd [] cpu
  obtain ⟨step,completions,c,rec,tid,nr,args,_⟩ := Pipe.visible_return current found phase kernel.quiet.1
    ready.safe.completions exec (by decide) rfl rfl
  have descr n : descriptorFile? t l.tid n = descriptorFile? s l.tid n := by
    simp only [descriptorFile?,t,returned,task?_setTask,↓reduceIte,found]; rfl
  have allowed : CallOk l.tid s c := by
    have no : c.number=SYS_ioctl := by rw [nr,num]; rfl
    refine ⟨tid,?_,fun op => False.elim ((by decide : SYS_ioctl ≠ SYS_open) (no.symm.trans op))⟩
    rw [no,args]
    change (((Engine.syscallArguments e.context).arg1==1) && ((Engine.syscallArguments e.context).arg2==0x5413))=true
    rw [fd,cmd]; decide
  refine ⟨step,⟨completions,ready.safe.files,fun n f hit => ready.safe.opened n f ((descr n).symm.trans hit),
    ?_,ready.safe.ttys,ready.safe.bounded⟩,⟨?_,by simp [Composition.decodeAt]⟩⟩
  · intro u sp sel space
    change (s.external.setTask l.tid {task with phase:=.user}).task? l.tid = some u at sel
    simp only [task?_setTask,↓reduceIte,Option.some.injEq] at sel
    subst u; exact ready.safe.mapped task sp found space
  · intro q h
    obtain ⟨j,hj,rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp h)
    cases Option.some.inj (hj.symm.trans rec)
    exact allowed

/-- Reflect the real ioctl reply and native handoff to the ordinary writer
    while schedules and timer expiries remain enabled. -/
theorem probePending {l : Launch} {used : Nat} {c : Call} {regs suffix}
    (operands : StdoutWrite.Operands c regs)
    (mode : Writable code (StdoutWrite.installed c) (word c.args 7+144) 4)
    (spill : Writable code (StdoutWrite.installed c) (c.rsp-32) 8)
    (next : ∀ {z : State image} {inner t w}, Agrees instrs.lifting z →
      Running z l.tid (StdoutWrite.block 3 Fn.__stdout_write.b3 w z.machine.external callbackFrames) →
      TravelReady l z.machine → StreamKernel l used z.machine →
      z.machine.external.currentSpace? = (StdoutWrite.installed c).currentSpace? →
      z.machine.external.backing = (StdoutWrite.installed c).backing →
      StdoutWrite.Child c Errno.ENOTTY.result z.machine.external inner →
      Thread.enterFn image "__stdio_write" inner.args inner.mem (regularFrames true) = some t →
      Span 7 (StdoutWrite.block 3 Fn.__stdout_write.b3 w z.machine.external callbackFrames) t →
      ExitPath l z.machine (suffix+armedCount z.machine.external))
    (budget : Nat) {x : State image} (ag : Agrees instrs.lifting x) (ready : TravelReady l x.machine)
    (kernel : StreamKernel l used x.machine) (pending : PendingCall x l.tid "__stdout_write" 2 3 callbackFrames regs)
    (space : x.machine.external.currentSpace?=(StdoutWrite.installed c).currentSpace?)
    (back : x.machine.external.backing=(StdoutWrite.installed c).backing)
    (room : 1+suffix+armedCount x.machine.external ≤ budget) : ExitPath l x.machine budget := by
  induction budget generalizing x with
  | zero => omega
  | succ b ih =>
    have same := congrArg (·.getD {}) space
    obtain ⟨_,extra,w,z,inner,t,call,child,en,walk,_⟩ := resumeProbe ag pending operands kernel.pipes kernel.quiet.2
      ready.exit.quiet ready.only (kernel.noHandler _) (Musl.Stdio.Exit.writableOfSpace same mode) (Musl.Stdio.Exit.writableOfSpace same spill)
    obtain ⟨task,e,found,phase,nr,args,_⟩ := pending.entry
    obtain ⟨go,safe,observe⟩ := probeRecord ready kernel pending.current found phase (nr.trans operands.number)
      ((congrArg RawArguments.arg1 args).trans operands.fd) ((congrArg RawArguments.arg2 args).trans operands.command)
    have eq := (LinuxUser.Step.Result.next.inj (go.symm.trans (step_next call.step).1)).1
    apply ExitPath.turn (SiteState.ofKernel found (by rw [phase]; intro h; cases h))
      (StateFacts.of_pendingCall_other pending (by rw [operands.number]; decide)
        (CallArgsOk.of_argsOk (by
          rw [operands.number]
          change ((callArguments regs).arg1 == 1 && (callArguments regs).arg2 == 0x5413) = true
          rw [operands.fd, operands.command]; decide) (by rw [operands.number]; decide)))
      ready.safe (advanceOfProductive (step_next call.step).1 rfl)
    intro d passive
    rcases pending.any ag d with reject | ⟨rfl,sched⟩ | ⟨as,rfl⟩ | ⟨file,as,rfl,_⟩ | ⟨pid,rfl,_⟩ | ⟨id,ev,rfl,_⟩ | ⟨_,rfl,_⟩
    · exact .inl (.inl (step_reject.mp reject))
    · exact .inl (.inr ⟨_,rfl,(step_next sched).1⟩)
    · by_cases empty : as=[]
      · subst as
        have mem := call.store.memory pending.current
        refine .inr ⟨_,(step_next call.step).1,observe,?_⟩
        exact (next call.agrees call.running (ready.phase call.store pending.current (eq ▸ safe))
          (kernel.phase call.store pending.current) (mem.1.trans space) (mem.2.trans back) child en
          (innerSpan en walk)).weaken (by rw [call.store.armedCount]; omega)
      · exact .inl (.inl (step_reject.mp (extra as empty)))
    · rcases ag.trigger_every file as with rejected | ⟨_,st,dl,tm,found,target,_,go,spent⟩
      · exact .inl (.inl (step_reject.mp rejected))
      · exact .inr ⟨_,(step_next go).1,⟨by simp [Composition.callAt],by simp [Composition.decodeAt]⟩,
          ih (ag.expired ..) (ready.expired dl tm found target) (kernel.expired dl tm found target)
            (pending.expired ..) space back (by omega)⟩
    · obtain ⟨_,_,alone,_⟩ := ready.exit.alone
      exact .inl (.inl (engine_reap_noExternalZombie pid alone.zombies))
    · exact .inl (.inl (engine_network_absent id ev (ready.absent id)))
    · exact passive.elim

end ProvableZdr.Llama2c.Main.Exit
