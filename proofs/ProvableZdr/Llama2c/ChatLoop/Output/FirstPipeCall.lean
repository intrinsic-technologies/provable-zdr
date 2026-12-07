import ProvableZdr.Llama2c.ChatLoop.Output.FirstProbeFrame
import ProvableZdr.Llama2c.Musl.Stdio.StdoutCall
import ProvableZdr.Llama2c.ChatLoop.Output.Direction
import ProvableZdr.Llama2c.ChatLoop.Output.WriterCall

namespace ProvableZdr.Llama2c.ChatLoop.Output.FirstProbe
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserPrelude LinuxUser.Syscalls
open LinuxUserProofs LinuxUserProofs.VM Musl.Stdio StdoutWrite PipeWrite Composition Img

structure Context where
  caller : Call
  launch : Launch
  space : AddressSpace
  epoch : KernelData

def Context.writer (a : Context) (c : Call) : Writer := ⟨c,1,a.launch.ports.sink,a.space,a.launch.tid⟩

/-- The selected pending ioctl accepted the empty answer and returned ENOTTY
    with the same kernel store. -/
def ProbeAnswer (c : Call) (before : KernelState) : Prop :=
  ∃ args, MadeCall before 16 (· = args) ∧ IoctlArgs c args ∧
    Syscalls.execute before.external 16 args [] profileCpu =
      .ok ⟨.returns Errno.ENOTTY.result,before.external,[]⟩

structure Probed (a : Context) (before : KernelState) (m : KernelData) : Prop where
  current : before.external.current=some a.launch.tid
  entered : ∃ prior, TimersExpired (installed a.caller) prior ∧ PhaseChanged prior before.external a.launch.tid
  resumed : PhaseChanged before.external m a.launch.tid

structure Room (a : Context) : Prop where
  file : FileRep a.caller.mem (word a.caller.args 7) .stdout
  access : FileAccess a.caller.mem (word a.caller.args 7)
  kernel : Kernel a.launch a.caller
  timers : VisitTimers a.epoch a.caller.mem
  ret : a.caller.Returnable
  spill : Writable code a.caller.mem (a.caller.rsp-32) 8
  apart : ∀ r ∈ StdoutWrite.writes a.caller, Apart a.caller.mem a.caller.rsp 8 r.1 r.2
  child : ∀ before m, Probed a before m → ∀ inner, Child a.caller Errno.ENOTTY.result m inner →
    WriterEntry (a.writer inner) ∧ ∀ r ∈ WriteRequest.footprint inner, Apart inner.mem a.caller.rsp 8 r.1 r.2

/-- The initial stdout callback contributes an empty ENOTTY answer followed
    by the installed writer's concrete writev record. -/
def spec : CallsSpec true where
  Ctx := Context
  pre a v m := a.caller.Holds v m ∧ Room a
  post a o rs := a.caller.Returns o ∧ o.values[22]=a.caller.args[22] ∧
    ∃ before m inner mid tail kernel, rs=(before,.reply [])::tail ∧
      ProbeAnswer a.caller before ∧ Probed a before m ∧ Child a.caller Errno.ENOTTY.result m inner ∧
      pipeWriteSpec.post (a.writer inner) mid tail ∧ word o.values 0=word mid.values 0 ∧
      TimersExpired mid.store o.store ∧ VisitTimers kernel o.store ∧
      ∃ writeBefore answers raw, tail=[(writeBefore,.reply answers)] ∧ WriteAnswer writeBefore answers raw kernel

private theorem resume {a : Context} (h : Room a) {K : Knows} {L : Lifting image K}
    {α : Type} {obs : KernelState → Decision → List α} {acc} {stack : List (Frame KernelData)} {before m v}
    (io : Probed a before m) (answer : ProbeAnswer a.caller before) (task : CallsTaskEntry m a.launch.tid)
    (saved : Saved a.caller v) (value : word v 0=Errno.ENOTTY.result) (df : v[22]=a.caller.args[22]) :
    CallsSegment L a.launch.tid obs (CallsEnd (K:=K) image spec a stack a.launch.tid obs acc) 81
      (acc++obs before (.reply [])) (block 3 Fn.__stdout_write.b3 v m stack) := by
  obtain ⟨prior,elapsed,phase⟩ := io.entered
  have changePhase := phase.trans io.resumed
  have current := phase.current.symm.trans io.current
  have space : Memory.space m=Memory.space a.caller.mem :=
    (congrArg (·.getD {}) ((changePhase.memory current).1.trans elapsed.memory.1)).trans (installedFrame a.caller).space
  have write {p n} (w : Writable code a.caller.mem p n) : Writable code m p n :=
    ⟨w.1,Accessible.of_space' space w.2.1,fun x hx => Apart.of_space' space (w.2.2 x hx)⟩
  obtain ⟨inner,t,child,entered,⟨n,bound,path⟩,innerDF⟩ := handoffDirection saved value
    (write (h.access.writeAt 144 4 (by decide) (by decide))) (write h.spill) stack
  obtain ⟨ready,away⟩ := h.child before m io inner child
  obtain ⟨u,entry,run⟩ := pipeWriteBudget 0 (a.writer inner) inner.args inner.mem (Nat.le_refl 0)
    ⟨⟨rfl,rfl⟩,ready⟩ (StdoutWrite.frames stack)
  obtain rfl := Option.some.inj (entered.symm.trans entry)
  obtain ⟨tag,view,original,timers⟩ := firstWriterFrame h.timers elapsed changePhase current child h.ret h.spill h.apart
  obtain ⟨_,eq⟩ := (childFrame a.caller Errno.ENOTTY.result m).eq
  have mem := child.memory.trans eq
  have nested : CallsTaskEntry inner.mem a.launch.tid := task.of_tasks (by rw [mem]) (by rw [mem])
  have tail_ : CallsSegment L a.launch.tid obs (CallsEnd (K:=K) image spec a stack a.launch.tid obs acc)
      (71+(2+1)) (acc++obs before (.reply [])) t := by
    apply Calls.resumeOrStop (b:=2) (run K L a.launch.tid nested.current nested.alone α obs _)
      (enterFn_store (Thread.Outcome.ofOption_eq_next.mpr entered) ▸ nested)
    · intro mid rs post _
      obtain ⟨writeBefore,answers,raw,kernel,receipt,effect,boundary⟩ := writerBoundaryAtReturn post ready.scratch
      obtain ⟨back,out,ep,abi,rax,store,timed⟩ := firstAfterWriter stack h.ret child tag view original away timers boundary
      have flag := Compute.Forward.Run.returnedDF ProvableZdr.Llama2c.Basic.Direction.frozen StdoutWrite.lookup
        (b:=6) (body:=Fn.__stdout_write.b6 place___stdout_write) rfl ep
      have callbackDF : mid.values[22]=inner.args[22] := by
        obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,last⟩ := post; exact last
      refine ⟨_,back,?_⟩
      apply CallReturn.segmentReturning ep rfl stack (fun loc => loc "__stdout_write" _ 6 _ StdoutWrite.lookup rfl)
      intro w k last atRet
      exact CallsEnd.of_returnThread (rs:=(before,.reply [])::rs) atRet
        ⟨abi,flag.trans (callbackDF.trans (innerDF.trans df)),before,m,inner,mid,rs,kernel,rfl,answer,io,child,
          post,rax,store ▸ last,timed.afterExpiry last,writeBefore,answers,raw,receipt,effect⟩ (by simp [callsObserved,List.append_assoc])
    · intro _ _ _ impossible; exact impossible.elim
    · intro _ _ _ impossible; exact impossible.elim
  exact (CallsInvariant.steps (fun loc => loc "__stdout_write" _ 3 _ StdoutWrite.lookup rfl) path tail_).mono (by omega)

theorem budget (limit : Nat) : CallsBudgetAt image "__stdout_write" spec limit 95 := by
  rintro a _ _ _ ⟨⟨rfl,rfl⟩,h⟩ stack
  obtain ⟨t,w,raw,start,⟨n,bound,path⟩,sys,saved,num,fd,cmd,ptr,entryDF⟩ :=
    StdoutWrite.requestDirection a.caller h.file h.access stack
  have req : Operands a.caller raw := ⟨saved,num,fd,cmd,ptr⟩
  refine ⟨t,start,?_⟩
  intro K L tid current only α obs acc
  obtain rfl := Option.some.inj (current.symm.trans h.kernel.current)
  have turn : CallsSegment L a.launch.tid obs (CallsEnd (K:=K) image spec a stack a.launch.tid obs acc)
      (81+2) acc (block 2 Fn.__stdout_write.b2 w (installed a.caller) stack) := by
    apply CallsInvariant.inlineSyscall StdoutWrite.syscallSite (·=raw)
    · intro k _
      refine ⟨raw,rfl,KernelStep.instruction StdoutWrite.syscallSite ?_⟩
      change (block 2 Fn.__stdout_write.b2 w k stack).blockStep image=_
      rw [Thread.blockStep_enter StdoutWrite.lookup,Fn.__stdout_write.b2_eval,Thread.transfer_call_sys] at sys ⊢
      cases sys; rfl
    · intro v eq y captured k call
      subst v
      have args := req.capture call.number call.live
      obtain ⟨descriptor,quiet,plain,handler⟩ := h.kernel.pending call.ready call.phase
      obtain ⟨enabled,every⟩ := stdoutProbeReply call.agrees call.pending args descriptor quiet plain handler call.alone
      refine ⟨enabled,?_⟩
      intro answers z u step running
      cases answers with
      | cons x xs =>
        have dispatch := Main.Exit.stdoutProbeDispatch call.pending.current descriptor plain
          (callArguments captured) args.fd args.command (x::xs) profileCpu
        have reject := call.pending.reply_input (K:=K) quiet (by rw [args.number]; simpa using dispatch)
        rw [reject] at step; contradiction
      | nil =>
        rcases every [] with reject | ⟨regs,out,returned,back⟩
        · rw [reject] at step; contradiction
        · cases back.step.symm.trans step
          cases running.thread_eq back.running
          obtain ⟨task,ref,found,nr,arguments⟩ := call.pending.madeCall
          have allowed : Spec.Llama2c.ttyArgsOk 16 (callArguments captured)=true := by
            change (((callArguments captured).arg1==1) && ((callArguments captured).arg2==0x5413))=true
            rw [args.fd,args.command]; decide
          have answer : ProbeAnswer a.caller y.machine :=
            ⟨callArguments captured,⟨task,ref,found,nr.trans args.number,arguments⟩,
              ⟨args.fd,args.command,args.pointer,allowed⟩,by
                simpa using Main.Exit.stdoutProbeDispatch call.pending.current descriptor plain
                  (callArguments captured) args.fd args.command [] profileCpu⟩
          have live : Saved a.caller regs := by
            apply args.toSaved.ofRegisters
            intro i member hi
            apply returned.2 i hi <;> intro same <;> subst i <;> contradiction
          exact resume h ⟨call.pending.current,⟨_,call.ready,call.phase⟩,back.store⟩ answer
            ⟨back.running.current,back.onlyTask rfl call.alone⟩ live (congrArg (Value.get 64) returned.1)
            ((returned.2 22 (by decide) (by decide) (by decide) (by decide)).trans
              ((call.live 22 (by decide) (by decide +kernel)).trans entryDF))
  exact (CallsInvariant.steps (fun loc => loc.enterFn start) path turn).mono (by omega)

theorem contract : SatisfiesCalls image "__stdout_write" spec := fun limit => ⟨95,budget limit⟩

theorem history {a o rs} (post : spec.post a o rs) : ∀ r ∈ rs, replyRule r := by
  obtain ⟨_,_,before,m,inner,mid,tail,_,rfl,made,_,_,writer,_⟩ := post
  intro r hr
  rcases List.mem_cons.mp hr with rfl | rest
  · intro p hp
    change p ∈ ((Ladder.completedSyscall Spec.P before []).map (before,·)).toList at hp
    obtain ⟨call,record,rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp hp)
    obtain ⟨args,actual,allowed,_⟩ := made
    obtain ⟨current,number,arguments⟩ := Mallocng.record_of_made actual record
    refine ⟨current,rfl,?_,?_⟩
    · change Spec.Llama2c.ttyArgsOk call.number call.arguments=true
      rw [number,arguments]; exact allowed.2.2.2
    · intro open_; exact absurd (number ▸ open_) (by decide)
  · exact writerHistory writer r rest

end ProvableZdr.Llama2c.ChatLoop.Output.FirstProbe
