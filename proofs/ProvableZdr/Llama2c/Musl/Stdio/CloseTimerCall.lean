import ProvableZdr.Llama2c.Musl.Stdio.CloseTimerEntry
import ProvableZdr.Llama2c.Musl.Stdio.CloseRecorded
import ProvableZdr.Llama2c.Musl.Stdio.Direction

namespace ProvableZdr.Llama2c.Musl.Stdio.Close
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM Img

def TimerPostFrom (a : Activation) (start : KernelData) (o : CFG.Output Value KernelData Reg.count) (rs : List (KernelState × Decision)) : Prop :=
  a.caller.Returns o ∧ word o.values 0=0 ∧
  ∃ before answers tid args k m, rs=[(before,.reply answers)] ∧ before.external.current=some tid ∧
    PhaseChanged start before.external tid ∧ MadeCall before 3 (·=args) ∧
    args.arg1=a.fd.signExtend 64 ∧ Spec.Llama2c.ttyArgsOk 3 args=true ∧ CloseOutcome before.external args 0 k ∧
    PhaseChanged k m tid ∧ m.currentFileTable?=before.external.currentFileTable?.map (·.erase a.fd.toNat) ∧
    m.ttys=before.external.ttys ∧ m.fileSystem=before.external.fileSystem ∧
    m.currentSpace?=before.external.currentSpace? ∧ m.backing=before.external.backing ∧ o.store=replyStore a.caller m ∧
    CallRecord.Completed tid 3 (a.fd.signExtend 64) 0 (before,.reply answers) ∧ o.values[22]=a.caller.args[22]

def timerSpec : CallsSpec true where
  Ctx := Activation
  pre a v m := a.caller.Holds v m ∧ TimerReady a
  post a o rs := ∃ start nominal, TimersExpired (saved a.caller) start ∧
    TimerPostFrom a start nominal rs ∧ TimersExpired nominal.store o.store ∧
    o = {nominal with store := o.store}

theorem timerBudget : ∀ limit, CallsBudgetAt image "__stdio_close" timerSpec limit 29 := by
  intro limit a v m _ hp s
  obtain ⟨⟨rfl,rfl⟩,h⟩ := hp
  obtain ⟨t,w,regs,enter,⟨n,bound,path⟩,sys,nr,arg,_,sp,abi,dfReq⟩ :=
    requestAt a.caller s a.fd h.read h.descriptor h.allowed h.rd h.wr
  refine ⟨t,enter,?_⟩
  intro K L tid _ _ α obs acc
  have site : CallsSegment L tid obs (CallsEnd (K:=K) image timerSpec a s tid obs acc) (19+2) acc
      (block 2 Fn.__stdio_close.b2 w (saved a.caller) s) := by
    apply CallsInvariant.inlineSyscall syscallSite (·=regs)
    · intro k expired
      rw [Thread.blockStep_enter lookup,Fn.__stdio_close.b2_eval,Thread.transfer_call_sys] at sys
      cases sys
      refine ⟨_,rfl,KernelStep.instruction syscallSite ?_⟩
      change (block 2 Fn.__stdio_close.b2 w k s).blockStep image = .kernel _ k (.block "__stdio_close" 2 3 s)
      rw [Thread.blockStep_enter lookup,Fn.__stdio_close.b2_eval,Thread.transfer_call_sys]
    · intro raw eq y captured k call
      subst raw
      obtain ⟨fd,rsp,kept,dfCap⟩ := capture call.live
      have num := call.number.trans nr
      have actual := fd.trans arg
      have pre := h.pending call.ready call.phase call.pending.current actual
      have prog := replyEvery_of_memory call.agrees call.pending call.alone (CloseOutcome y.machine.external (callArguments captured))
        pre.quiet num (fun answers => close_every_of_ready _ _ answers pre.ready)
        (fun _ _ e => e.memory pre.ready.kvm) (fun _ _ e => e.processes pre.ready.kvm)
        (fun _ _ e => e.restart) (fun _ _ e => e.armedCount pre.ready.kvm) (close_reply_exists _ _ pre.ready profileCpu)
        lookup (by rfl) resumeAddress pre.handler
      refine ⟨prog,?_⟩
      intro answers z u step running
      rcases pendingResult a.caller s call.agrees call.pending pre.quiet num pre.ready pre.lowFd pre.live pre.handler answers
          (rsp.trans sp) (abi.trans kept) pre.rd pre.wr pre.ret pre.tag h.ret.2 pre.apart with
        no|⟨out,scope,state,e,regs',resume,table,tty,fs,space,backing,o,steps,returned,zero,store⟩
      · rw [no] at step; contradiction
      · have eq := resume.step.symm.trans step; cases eq
        have eq := running.thread_eq resume.running; subst u
        obtain ⟨task,ref,found,number,arguments⟩ := call.pending.madeCall
        have made : MadeCall y.machine 3 (·=callArguments captured) := ⟨task,ref,found,number.trans num,arguments⟩
        have allowed : Spec.Llama2c.ttyArgsOk 3 (callArguments captured)=true := by
          change Spec.Llama2c.fdIn (callArguments captured).arg1 [3,4]=true
          rw [actual]; rcases h.allowed with eq|eq <;> rw [eq] <;> decide
        have dfOut : o.values[22] = a.caller.args[22] :=
          (Direction.within (f:="__stdio_close") (b:=3) (by decide) (by rw [Thread.enter_of_func lookup]; rfl) steps).trans
            ((regs'.2 22 (by decide) (by decide) (by decide) (by decide)).trans (dfCap.trans dfReq))
        apply CallReturn.segmentReturning steps rfl s (fun loc => loc "__stdio_close" _ 3 _ lookup rfl)
        intro x actualStore elapsed ending
        apply CallsEnd.of_returnThread (rs:=[(y.machine,.reply answers)]) ending
        · refine ⟨k,o,call.ready,?_,elapsed,rfl⟩
          exact ⟨returned,zero,y.machine,answers,tid,callArguments captured,out,z.machine.external,rfl,call.pending.current,
            call.phase,made,actual,allowed,e,resume.store,table,tty,fs,space,backing,store,actual ▸ completed call.pending pre.quiet pre.ready.kvm num allowed e resume.step,dfOut⟩
        · simp [callsObserved]
  exact (CallsInvariant.steps (fun loc => loc.enterFn enter) path site).mono (by omega)

theorem timerContract : SatisfiesCalls image "__stdio_close" timerSpec := fun limit => ⟨29,timerBudget limit⟩

end ProvableZdr.Llama2c.Musl.Stdio.Close
