import ProvableZdr.Llama2c.Musl.Stdio.ReadFileReturn
import ProvableZdr.Llama2c.Musl.Stdio.ReadFileEntry
import ProvableZdr.Llama2c.Musl.Stdio.CallReturn

namespace ProvableZdr.Llama2c.Musl.Stdio.ReadFile
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM Img ReadRequest

structure Activation where
  caller : Call
  buf : Ptr
  fd : BitVec 32
  space : AddressSpace
  size : Nat
  pages : ReadFileVector.Pages
  source : Source caller buf fd space size pages

structure Ready (a : Activation) : Prop where
  input : Input a.caller a.buf a.fd
  layout : Layout a.caller a.buf
  scratch : Scratch a.caller a.buf
  ret : a.caller.Returnable
  quiet : CurrentQuiet a.caller.mem
  unarmed : NoArmedTimer a.caller.mem
  handler : ∀ t, a.caller.mem.current=some t → ¬HandlerAt a.caller.mem t (retPC (mode a.caller))

def PostFrom (a : Activation) (start : KernelData) (o : CFG.Output Value KernelData Reg.count) (rs : List (KernelState × Decision)) : Prop :=
  let c := a.caller
  c.Returns o ∧ o.values[22]=c.args[22] ∧
  ∃ (before : KernelState) (answers : List Answer) (tid : Tid) (raw : Ptr) (out m : KernelData) (v : Regs) (file : ReadFileVector.File c before.external),
    rs=[(before,.reply answers)] ∧ before.external.current=some tid ∧ PhaseChanged start before.external tid ∧
    MadeCall before (if word c.args 2=1 then 0 else 19) (fun args =>
      args.arg1=a.fd.signExtend 64 ∧ args.arg2=(if word c.args 2=1 then a.buf else vector c) ∧
      args.arg3=(if word c.args 2=1 then 1024 else 2) ∧ Spec.Llama2c.ttyArgsOk (if word c.args 2=1 then 0 else 19) args=true) ∧
    file.file.openFile=a.source.file.file.openFile ∧ file.file.file=a.source.file.file.file ∧
    file.file.entry=a.source.file.file.entry ∧ Data file a.buf a.size a.pages raw out ∧ PhaseChanged out m tid ∧
    Returned c a.buf raw v m o

abbrev Post (a : Activation) := PostFrom a (prepared a.caller a.buf)

def spec : CallsSpec true where
  Ctx := Activation
  pre a v m := a.caller.Holds v m ∧ Ready a
  post := Post

private noncomputable abbrev siteThread (s : Bool) (v : Regs) (m : KernelData) (frames : List (Frame KernelData)) :
    Thread KernelData := ⟨"__stdio_read",siteId s,0,⟨v,(if s then Fn.__stdio_read.b9 else Fn.__stdio_read.b3) place___stdio_read,m⟩,frames⟩

private theorem siteThread_eq (s : Bool) (v : Regs) (m : KernelData) (frames : List (Frame KernelData)) :
    atSite s v m frames=siteThread s v m frames := by cases s <;> rfl

set_option maxRecDepth 8192 in
theorem budget : ∀ limit, CallsBudgetAt image "__stdio_read" spec limit 70 := by
  intro limit a v m _ hp s
  obtain ⟨⟨rfl,rfl⟩,h⟩ := hp
  let c := a.caller
  let scalar := mode c
  let mem := prepared c a.buf
  obtain ⟨t,x,regs,enter,⟨n,bound,path⟩,sys,req⟩ := requestAt c a.buf a.fd s h.input
  rw [siteThread_eq] at path sys
  have target : (if word c.args 2=1 then Resume.block "__stdio_read" 9 10 s else Resume.block "__stdio_read" 3 4 s) =
      .block "__stdio_read" (siteId scalar) (replyId scalar) s := by
    by_cases one : word c.args 2=1
    · rw [ite_eq_left one,show scalar=true from decide_eq_true one]; rfl
    · rw [ite_eq_right one,show scalar=false from decide_eq_false one]; rfl
  rw [target] at sys
  have request : Request c a.buf a.fd (scalar=true) regs := by simpa only [scalar,mode,decide_eq_true_eq] using req
  obtain ⟨back,eq⟩ := (frame c a.buf).eq
  have nt : NoArmedTimer mem := by unfold mem; rw [eq]; exact h.unarmed
  have quiet : CurrentQuiet mem := by unfold mem; rw [eq]; exact h.quiet
  refine ⟨t,enter,?_⟩
  intro K L tid _ _ α obs acc
  have atCall : CallsSegment L tid obs (CallsEnd (K:=K) image spec a s tid obs acc) (46+2) acc (siteThread scalar x mem s) := by
    apply CallsInvariant.inlineSyscall (syscallSite scalar) (·=regs)
    · intro k expired
      obtain rfl := CallReturn.expiry_eq nt expired
      exact ⟨regs,rfl,KernelStep.instruction (syscallSite scalar) sys⟩
    · intro raw same y captured k call
      subst raw
      obtain rfl := CallReturn.expiry_eq nt call.ready
      have operands : Request c a.buf a.fd (word c.args 2=1) captured := by
        simpa only [scalar,mode,decide_eq_true_eq] using capture scalar h.input request call.number call.live
      have cur := call.phase.current.symm.trans call.pending.current
      have old : c.mem.current=some tid := by change (prepared c a.buf).current=_ at cur; rwa [eq] at cur
      obtain ⟨e,opened,inode,entry⟩ := a.source.pending h.input call.phase call.pending.current
      have handler : ¬HandlerAt y.machine.external tid (retPC scalar) := by
        intro bad; have prev := call.phase.handlerAt.mp bad
        change HandlerAt (prepared c a.buf) tid _ at prev; rw [eq] at prev
        exact h.handler tid old prev
      have still := call.phase.noArmedTimer nt
      let effect := Outcome e.file a.buf a.size a.pages
      have restart (raw out) (eff : effect raw out) : Errno.restartCode? raw = none := by
        cases eff.data with
        | error err => cases err <;> decide
        | copied _ _ req _ _ _ _ _ => exact restartCode?_ofNat (Nat.le_trans req e.small)
      have prog := replyEvery_of_memory call.agrees call.pending call.alone effect (call.phase.currentQuiet quiet) rfl
        (e.every operands) (fun _ _ eff => eff.memory) (fun _ _ eff => eff.processes) restart
        (fun _ _ eff => Nat.le_of_eq eff.data.armedCount_eq)
        (e.witness operands) (syscallSite scalar).func (retBlock scalar) (retAddress scalar) handler
      refine ⟨prog,?_⟩
      intro answers z u step running
      rcases call.pending.reply_memory_every call.agrees effect (call.phase.currentQuiet quiet) rfl
        (e.every operands) (fun _ _ eff => eff.memory) (fun _ _ eff => eff.processes) restart
        (syscallSite scalar).func (retBlock scalar) (retAddress scalar) handler answers with
        rejected | ⟨raw,out,eff,scope,z',registers,resume⟩
      · rw [rejected] at step; contradiction
      · cases resume.step.symm.trans step
        have same := running.thread_eq resume.running; subst u
        obtain ⟨o,ran,abi,df,done_⟩ := finish h.input h.layout h.scratch h.ret operands registers e.small call.phase
          call.pending.current eff.data resume.store
        obtain ⟨task,ref,found,num,args⟩ := call.pending.madeCall
        have allowed := operands.allowed
        rw [operands.nr] at allowed
        have actual : (if word c.args 2=1 then (0 : Ptr) else 19).toNat=(if word c.args 2=1 then 0 else 19) := by
          split <;> rfl
        rw [actual] at allowed
        apply CallReturn.segment (L:=L) (tid:=tid) (obs:=obs) ran rfl s (resume.store.noArmedTimer (eff.data.unarmed still))
          (fun loc => loc "__stdio_read" _ (replyId scalar) _ (syscallSite scalar).func (retBlock scalar))
          (Q:=CallsEnd (K:=K) image spec a s tid obs acc) (acc:=acc++obs y.machine (.reply answers))
        intro next returned
        apply CallsEnd.of_returnThread (rs:=[(y.machine,.reply answers)]) returned
        · refine ⟨abi,df,y.machine,answers,tid,raw,out,z.machine.external,scope,e.file,rfl,call.pending.current,
            call.phase,⟨task,ref,found,num.trans operands.nr,?_⟩,opened,inode,entry,eff.data,resume.store,done_⟩
          rw [args]; exact ⟨operands.descriptor,operands.base,operands.length,allowed⟩
        · simp [callsObserved]
  exact (CallsInvariant.steps (fun loc => loc.enterFn enter) path atCall).mono (by omega)

theorem contract : SatisfiesCalls image "__stdio_read" spec := fun limit => ⟨70,budget limit⟩

structure TimerReady (a : Activation) : Prop where
  input : Input a.caller a.buf a.fd
  layout : Layout a.caller a.buf
  scratch : Scratch a.caller a.buf
  ret : a.caller.Returnable
  quiet : CurrentQuiet a.caller.mem
  handler : ∀ t, a.caller.mem.current=some t → ¬HandlerAt a.caller.mem t (retPC (mode a.caller))

/-- Read callback with timer histories on both sides of the regular file
    read. The nominal return records musl's writes and the actual output
    carries any endpoint expiries without changing the registers. -/
def timerSpec : CallsSpec true where
  Ctx := Activation
  pre a v m := a.caller.Holds v m ∧ TimerReady a
  post a o rs := ∃ start nominal, TimersExpired (prepared a.caller a.buf) start ∧
    PostFrom a start nominal rs ∧ TimersExpired nominal.store o.store ∧
    o = {nominal with store := o.store}

set_option maxRecDepth 8192 in
theorem timerBudget : ∀ limit, CallsBudgetAt image "__stdio_read" timerSpec limit 70 := by
  intro limit a v m _ hp s
  obtain ⟨⟨rfl,rfl⟩,h⟩ := hp
  let c := a.caller
  let scalar := mode c
  let mem := prepared c a.buf
  obtain ⟨t,x,regs,enter,⟨n,bound,path⟩,sys,req⟩ := requestAtAnyStore c a.buf a.fd s h.input
  rw [siteThread_eq] at path
  simp only [siteThread_eq] at sys
  have target : (if word c.args 2=1 then Resume.block "__stdio_read" 9 10 s else Resume.block "__stdio_read" 3 4 s) =
      .block "__stdio_read" (siteId scalar) (replyId scalar) s := by
    by_cases one : word c.args 2=1
    · rw [ite_eq_left one,show scalar=true from decide_eq_true one]; rfl
    · rw [ite_eq_right one,show scalar=false from decide_eq_false one]; rfl
  simp only [target] at sys
  have request : Request c a.buf a.fd (scalar=true) regs := by simpa only [scalar,mode,decide_eq_true_eq] using req
  obtain ⟨back,eq⟩ := (frame c a.buf).eq
  have quiet : CurrentQuiet mem := by unfold mem; rw [eq]; exact h.quiet
  refine ⟨t,enter,?_⟩
  intro K L tid _ _ α obs acc
  have atCall : CallsSegment L tid obs (CallsEnd (K:=K) image timerSpec a s tid obs acc) (46+2) acc (siteThread scalar x mem s) := by
    apply CallsInvariant.inlineSyscall (syscallSite scalar) (·=regs)
    · intro k expired
      exact ⟨regs,rfl,KernelStep.instruction (syscallSite scalar) (sys k)⟩
    · intro raw same y captured k call
      subst raw
      have expired : TimersExpired mem k := call.ready
      have operands : Request c a.buf a.fd (word c.args 2=1) captured := by
        simpa only [scalar,mode,decide_eq_true_eq] using capture scalar h.input request call.number call.live
      have cur := expired.memory.2.2.1.symm.trans (call.phase.current.symm.trans call.pending.current)
      have old : c.mem.current=some tid := by change (prepared c a.buf).current=_ at cur; rwa [eq] at cur
      obtain ⟨e,opened,inode,entry⟩ := a.source.pendingAfter h.input expired call.phase call.pending.current
      have handler : ¬HandlerAt y.machine.external tid (retPC scalar) := by
        intro bad; have prev := (expiredHandler expired).mp (call.phase.handlerAt.mp bad)
        change HandlerAt (prepared c a.buf) tid _ at prev; rw [eq] at prev
        exact h.handler tid old prev
      let effect := Outcome e.file a.buf a.size a.pages
      have restart (raw out) (eff : effect raw out) : Errno.restartCode? raw = none := by
        cases eff.data with
        | error err => cases err <;> decide
        | copied _ _ req _ _ _ _ _ => exact restartCode?_ofNat (Nat.le_trans req e.small)
      have prog := replyEvery_of_memory call.agrees call.pending call.alone effect (call.phase.currentQuiet (expiredCurrentQuiet expired quiet)) rfl
        (e.every operands) (fun _ _ eff => eff.memory) (fun _ _ eff => eff.processes) restart
        (fun _ _ eff => Nat.le_of_eq eff.data.armedCount_eq)
        (e.witness operands) (syscallSite scalar).func (retBlock scalar) (retAddress scalar) handler
      refine ⟨prog,?_⟩
      intro answers z u step running
      rcases call.pending.reply_memory_every call.agrees effect (call.phase.currentQuiet (expiredCurrentQuiet expired quiet)) rfl
        (e.every operands) (fun _ _ eff => eff.memory) (fun _ _ eff => eff.processes) restart
        (syscallSite scalar).func (retBlock scalar) (retAddress scalar) handler answers with
        rejected | ⟨raw,out,eff,scope,z',registers,resume⟩
      · rw [rejected] at step; contradiction
      · cases resume.step.symm.trans step
        have same := running.thread_eq resume.running; subst u
        obtain ⟨o,ran,abi,df,done_⟩ := finishAcross h.input h.layout h.scratch h.ret operands registers e.small
          (Across.of_dataAfter expired call.phase call.pending.current eff.data resume.store) eff.data
        obtain ⟨task,ref,found,num,args⟩ := call.pending.madeCall
        have allowed := operands.allowed
        rw [operands.nr] at allowed
        have actual : (if word c.args 2=1 then (0 : Ptr) else 19).toNat=(if word c.args 2=1 then 0 else 19) := by
          split <;> rfl
        rw [actual] at allowed
        apply CallReturn.segmentReturning (L:=L) (tid:=tid) (obs:=obs) ran rfl s
          (fun loc => loc "__stdio_read" _ (replyId scalar) _ (syscallSite scalar).func (retBlock scalar))
          (Q:=CallsEnd (K:=K) image timerSpec a s tid obs acc) (acc:=acc++obs y.machine (.reply answers))
        intro next actualStore elapsed returned
        apply CallsEnd.of_returnThread (rs:=[(y.machine,.reply answers)]) returned
        · refine ⟨k, o, expired, ?_, elapsed, rfl⟩
          refine ⟨abi,df,y.machine,answers,tid,raw,out,z.machine.external,scope,e.file,rfl,call.pending.current,
            call.phase,⟨task,ref,found,num.trans operands.nr,?_⟩,opened,inode,entry,eff.data,resume.store,done_⟩
          rw [args]; exact ⟨operands.descriptor,operands.base,operands.length,allowed⟩
        · simp [callsObserved]
  exact (CallsInvariant.steps (fun loc => loc.enterFn enter) path atCall).mono (by omega)

theorem timerContract : SatisfiesCalls image "__stdio_read" timerSpec :=
  fun limit => ⟨70, timerBudget limit⟩

end ProvableZdr.Llama2c.Musl.Stdio.ReadFile
