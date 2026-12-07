import ProvableZdr.Llama2c.Musl.Stdio.StdoutReturn
import ProvableZdr.Llama2c.Musl.Stdio.StdoutDirection
import ProvableZdr.Llama2c.Calls.Segments

namespace ProvableZdr.Llama2c.Musl.Stdio.StdoutWrite
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM Img

abbrev IoctlArgs (c : Call) (args : RawArguments) : Prop :=
  args.arg1=1 ∧ args.arg2=0x5413 ∧ args.arg3=c.rsp-16 ∧ Spec.Llama2c.ttyArgsOk 16 args=true

def Post (a : Activation) (o : Out) (rs : List (KernelState × Decision)) : Prop :=
  a.caller.Returns o ∧ ∃ before answers tid raw k m inner childOut tail,
    rs=(before,.reply answers)::tail ∧ MadeCall before 16 (IoctlArgs a.caller) ∧
    AfterIoctl a.caller a.space tid before raw k m ∧ Child a.caller raw m inner ∧
    WriteRequest.Post (writer a inner) childOut tail ∧ word o.values 0=word childOut.values 0 ∧ o.store=childOut.store

def spec : CallsSpec true where
  Ctx := Activation
  pre a v m := a.caller.Holds v m ∧ Ready a
  post := Post

abbrev directionSpec := withDirection spec Activation.caller

private theorem resumeWriter {a : Activation} (ready : Ready a) {K : Knows} {L : Lifting image K} {tid}
    {α : Type} {obs : KernelState → Decision → List α} {acc} {s : List (Frame KernelData)}
    {before ans raw k m v} (io : AfterIoctl a.caller a.space tid before raw k m)
    (made : MadeCall before 16 (IoctlArgs a.caller)) (current : CallsTaskEntry m tid)
    (saved : Saved a.caller v) (val : word v 0=raw) (df : v[22]=a.caller.args[22]) :
    CallsSegment L tid obs (CallsEnd (K:=K) image directionSpec a s tid obs acc) 81
      (acc++obs before (.reply ans)) (block 3 Fn.__stdout_write.b3 v m s) := by
  obtain ⟨mode,spill⟩ := ready.geometry io
  obtain ⟨inner,t,child,entered,⟨n,bound,path⟩,innerDF⟩ := handoffDirection saved val mode spill s
  obtain ⟨w,hentry,run⟩ := WriteRequest.directionBudget 0 (writer a inner) inner.args inner.mem (Nat.le_refl 0)
    ⟨rfl,rfl,(ready.child _ _ _ _ _ io _ child).1⟩ (frames s)
  rw [entered] at hentry; cases hentry
  obtain ⟨tag,_,_,cur,tasks⟩ := ready.childMemory io child
  have incoming := current.of_tasks cur tasks
  have store := enterFn_store (Thread.Outcome.ofOption_eq_next.mpr entered)
  have body := run K L tid incoming.current incoming.alone α obs (acc++obs before (.reply ans))
  have tail : CallsSegment L tid obs (CallsEnd (K:=K) image directionSpec a s tid obs acc) (71+(2+1))
      (acc++obs before (.reply ans)) t := by
    apply Calls.resumeOrStop body (store ▸ incoming)
    · intro o rs postDF _
      obtain ⟨post,flag⟩ := postDF
      change WriteRequest.Post (writer a inner) o rs at post
      obtain ⟨r,_,nt,_⟩ := post.boundary (ready.child _ _ _ _ _ io _ child).1
      have guard := r.1.trans (congrArg (fun a : Ptr => some (⟨64,a⟩ : Value)) tag)
      refine ⟨_,hardwareReturn o s guard,?_⟩
      obtain ⟨final,done_,abi,rax,memory⟩ := epilogue ready io child post
      have ep : Thread.enter image "__stdout_write" 6 o.values o.store []=some (block 6 Fn.__stdout_write.b6 o.values o.store []) := by rw [Thread.enter_of_func lookup]; rfl
      have finalFlag := (Direction.within (by decide) ep done_).trans (flag.trans (innerDF.trans df))
      apply CallReturn.segment done_ rfl s nt (fun loc => loc "__stdout_write" _ 6 _ lookup rfl)
      intro u hu
      apply CallsEnd.of_returnThread (rs:=(before,.reply ans)::rs) hu
      · exact ⟨⟨abi,before,ans,tid,raw,k,m,inner,o,rs,rfl,made,io,child,post,rax,memory⟩,finalFlag⟩
      · simp [callsObserved,List.append_assoc]
    · intros _ _ _ impossible; exact False.elim impossible
    · intros _ _ _ impossible; exact False.elim impossible
  exact (CallsInvariant.steps (fun loc => loc "__stdout_write" _ 3 _ lookup rfl) path tail).mono (by omega)

/-- Every first write installs the normal callback, issues the real ioctl,
then issues the ordinary writev under its nested return guard. Both replies,
their memory effects, the return value and the restored caller are recorded. -/
theorem directionBudget : ∀ limit, CallsBudgetAt image "__stdout_write" directionSpec limit 95 := by
  intro limit a v m _ hp s
  obtain ⟨⟨rfl,rfl⟩,ready⟩ := hp
  obtain ⟨t,w,raw,entry,⟨n,bound,path⟩,sys,saved,num,fd,cmd,ptr,entryDF⟩ := requestDirection a.caller ready.file ready.access s
  have req : Operands a.caller raw := ⟨saved,num,fd,cmd,ptr⟩
  refine ⟨t,entry,?_⟩
  intro K L tid _ _ α obs acc
  have nt := ready.env.unarmedInstalled
  have site : CallsSegment L tid obs (CallsEnd (K:=K) image directionSpec a s tid obs acc) (81+2) acc
      (block 2 Fn.__stdout_write.b2 w (installed a.caller) s) := by
    apply CallsInvariant.inlineSyscall syscallSite (·=raw)
    · intro k expired
      have eq := CallReturn.expiry_eq nt expired; subst k
      exact ⟨raw,rfl,KernelStep.instruction syscallSite sys⟩
    · intro regs eq y captured k call
      subst regs
      have eq := CallReturn.expiry_eq nt call.ready; subst k
      have args := req.capture call.number call.live
      have buffer := ready.window.pending call.phase call.pending.current
      obtain ⟨⟨d,ordinary⟩,quiet,handler,kvm⟩ := ready.env.pending call.phase call.pending.current
      obtain ⟨progress,every⟩ := repliesDirection call.agrees call.pending args buffer d ordinary quiet kvm handler call.alone
      refine ⟨progress,?_⟩
      intro ans z u step running
      rcases every ans with no|⟨value,kernel,left,state,effect,rax,live,replyDF,back⟩
      · rw [no] at step; contradiction
      · have actual := back.step.symm.trans step; cases actual
        have actual := running.thread_eq back.running; subst u
        have io : AfterIoctl a.caller a.space tid y.machine value kernel z.machine.external :=
          ⟨call.pending.current,call.phase,effect,back.store⟩
        obtain ⟨task,ref,found,nr,arguments⟩ := call.pending.madeCall
        have allowed : Spec.Llama2c.ttyArgsOk 16 (callArguments captured)=true := by
          change (((callArguments captured).arg1==1) && ((callArguments captured).arg2==0x5413))=true
          rw [args.fd,args.command]; decide
        have made : MadeCall y.machine 16 (IoctlArgs a.caller) :=
          ⟨task,ref,found,nr.trans args.number,arguments ▸ ⟨args.fd,args.command,args.pointer,allowed⟩⟩
        have df := replyDF.trans ((call.live 22 (by decide) (by decide +kernel)).trans entryDF)
        exact resumeWriter ready io made ⟨back.running.current,back.onlyTask (effect.memory buffer).2.1 call.alone⟩ live rax df
  exact (CallsInvariant.steps (fun loc => loc.enterFn entry) path site).mono (by omega)

theorem budget (limit : Nat) : CallsBudgetAt image "__stdout_write" spec limit 95 :=
  forgetDirection (directionBudget limit)

theorem contract : SatisfiesCalls image "__stdout_write" spec := fun limit => ⟨95,budget limit⟩

end ProvableZdr.Llama2c.Musl.Stdio.StdoutWrite

