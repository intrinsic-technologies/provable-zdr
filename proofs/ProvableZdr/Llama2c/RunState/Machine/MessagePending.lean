import ProvableZdr.Llama2c.RunState.Machine.MessageEffect
import ProvableZdr.Llama2c.RunState.Machine.MessageShutdown

namespace ProvableZdr.Llama2c.RunState.Machine
open X86 X86Proofs LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM
open Img Spec Spec.Llama2c Composition Composition.CallLegs Llama2c.Main Llama2c.Main.Exit Musl.Stdio WriteRequest Llama2c.Calls LinuxUser.Syscalls

/-- Every accepted answer to the pending stderr write uses the same device
    reply answers the callback. An intervening expiry debits one armed timer. -/
theorem messageWritePending {l s J c core writer sp regs above}
    (input : MessageInput l s J c) (reached : MessageWriterAt c core writer)
    (fp : Fwrite.fp c=stderr) (src : Fwrite.src c=0x413000) (len : Fwrite.total c=15)
    (device : PipeDevice l) (saved : PipeWrite.FwriteFrame c core writer)
    (source : Source writer sp) (scratch : Scratch writer) (env : PipeWrite.Environment writer 2 l.ports.sink)
    (quiet : Free.ReturnTimers writer.mem l.tid) (window : Window c.mem (c.rsp+8) 2216 above)
    (floor : 0x419000≤(c.rsp+8).toNat-2216)
    (req : Request writer 2 (iovAddr writer) (iovCount writer) (buffered writer+count writer) regs)
    (budget : Nat) {x : LinuxUserProofs.VM.State image} {prior : KernelData}
    (ag : Agrees instrs.lifting x) (ready : TravelReady l x.machine) (pipes : PipeFrame l x.machine)
    (funds : MessageFunds l x.machine) (pend : PendingCall x l.tid "__stdio_write" 11 12 (Fwrite.frames messageFwriteFrames) regs)
    (times : TimersExpired (prepared writer) prior) (phase : PhaseChanged prior x.machine.external l.tid)
    (room : 223+armedCount x.machine.external≤budget) : TerminalGame l x budget := by
  induction budget generalizing x prior with
  | zero => omega
  | succ b ih =>
    obtain ⟨task,e,found,sys,num,args,_⟩ := pend.entry
    have nr : pipeNumber e=SYS_writev := congrArg BitVec.toNat (num.trans req.number)
    have fd : (pipeArgs e).arg1=2 := (congrArg RawArguments.arg1 args).trans req.descriptor
    have vec := (congrArg RawArguments.arg2 args).trans req.iovec
    have arity := (congrArg RawArguments.arg3 args).trans req.length
    have pending : PendingPipe l x.machine e := ⟨pend.current,⟨task,found,sys⟩,.inr (.inr nr)⟩
    obtain ⟨buffers,_⟩ := env.pending source reached.input times phase pend.current req
    have mem := phase.memory (phase.current.symm.trans pend.current)
    have charge := preparedCharge input reached fp src len (mem.1.trans times.memory.1) (mem.2.trans times.memory.2.1) funds.sink
    have silent : PipeQuiet x.machine := by
      refine ⟨?_,funds.kernel.noKvm⟩
      intro tid t hit
      cases ready.only tid t hit
      exact (ready.exit.quiet.task pend.current hit).toTaskQuiet
    obtain ⟨r,turn⟩ := PipeWrite.diagnosticTurn (p:=0x413000) (n:=15) (trailing:=false)
      device pending pipes ready.safe silent buffers funds.kernel nr fd vec arity reached.vector (by decide) charge
    have admitted {e'} (other : PendingPipe l x.machine e') : PipeQuiet x.machine ∧ Nonempty (PipeRequest l x.machine e') := by
      obtain ⟨_,⟨t,hit,wait⟩,_⟩ := other
      cases Option.some.inj (hit.symm.trans found)
      cases wait.symm.trans sys
      exact ⟨silent,⟨r⟩⟩
    apply terminalGameTurn ag pipes admitted (SiteState.ofKernel found (by rw [sys];intro h;cases h))
      (StateFacts.of_syscall_other found sys (by
        rw [syscallNumber_toNat_eq]; change pipeNumber e ≠ 0 ∧ pipeNumber e ≠ 19; rw [nr]; decide)
        (by rw [syscallNumber_toNat_eq]; exact r.callArgsOk))
      ready.safe turn.advance (writerReject ready)
    intro d passive
    rcases pend.any ag d with rej | ⟨rfl,sched⟩ | ⟨answers,rfl⟩ | ⟨f,answers,rfl,_⟩ | ⟨pid,rfl,_⟩ | ⟨id,ev,rfl,_⟩ | ⟨_,rfl,_⟩
    · exact .inl rej
    · exact .inr (.inl ⟨_,rfl,sched⟩)
    · rcases (PipeWrite.callback ag ready.only pend times phase req reached.input source scratch env reached.lowRet).2 answers with
        reject | ⟨raw,k,w,y,mid,ret,path,post⟩
      · exact .inl reject
      · have returned := (turn.accepted (step_next ret.step).1).2
        obtain ⟨vr,equal⟩ := messageEffectReady ready returned post
        have observed : Observed l x.machine (.reply answers) := by
          obtain ⟨rec,_,seen,_,_,_,ok,_⟩ := returned.completed
          refine ⟨?_,by simp [Composition.decodeAt]⟩
          intro q h
          obtain ⟨j,hj,rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp h)
          cases Option.some.inj (hj.symm.trans seen)
          exact ok
        have tail := messageAfterReply input reached fp src len saved scratch quiet window floor ret post path vr returned.frame
        exact .inr (.inr ⟨_,ret.step,observed,Nat.le_of_eq equal,tail.weaken (by rw [equal];omega)⟩)
    · rcases ag.trigger_every f answers with rej | ⟨opened,st,dl,tm,found,target,armed,go,spent⟩
      · exact .inl rej
      · have before : prior.openFiles.openFiles.get? f=some opened := by
          obtain ⟨_,_,_,_,_,eq⟩ := phase
          rw [eq] at found; exact found
        exact .inr (.inr ⟨_,go,⟨by simp [Composition.callAt],by simp [Composition.decodeAt]⟩,by omega,
          ih (ag.expired ..) (messageExpiryReady ready dl tm found target) (BuildTokenizerSampler.pipeFrameAfterExpiry dl tm pipes found target)
            (funds.expired tm found target armed) (pend.expired ..) (times.appendExpiry tm before target armed)
            (phase.expired ..) (by omega)⟩)
    · exact .inl (step_reject.mpr (writerReject ready (d:=.reapExternal pid) rfl))
    · exact .inl (step_reject.mpr (writerReject ready (d:=.network id ev) rfl))
    · exact passive.elim

end ProvableZdr.Llama2c.RunState.Machine
