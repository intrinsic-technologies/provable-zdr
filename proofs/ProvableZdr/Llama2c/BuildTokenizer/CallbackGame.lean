import ProvableZdr.Llama2c.BuildTokenizer.FaultProcessIO
import ProvableZdr.Llama2c.BuildTokenizer.Machine.FaultTimers
import ProvableZdr.Llama2c.BuildTokenizer.CallbackMemory
import ProvableZdr.Llama2c.BuildTokenizer.CallbackKernel

namespace ProvableZdr.Llama2c.BuildTokenizer.NullCallback
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Musl.Stdio.ReadRequest Musl.Stdio.ReadFile

structure Activation where
  caller : Call
  buf : Ptr
  fd : BitVec 32
  space : AddressSpace
  size : Nat
  pages : ReadFileVector.Pages
  source : Source caller buf fd space size pages caller.mem

abbrev Log := List (KernelState × Decision)

/-- One observed kernel reply tied to its original descriptor, inode,
    file contents and file offset in the real pre-reply state. -/
def LoggedFrom (a : Activation) (start : KernelData) (tid : Tid) (rs : Log) (raw : Ptr) (m : KernelData) : Prop :=
  let c:=a.caller
  ∃ (before : KernelState) (answers : List Answer) (out : KernelData) (file : ReadFileVector.File c before.external),
    rs=[(before,.reply answers)] ∧ before.external.current=some tid ∧ PhaseChanged start before.external tid ∧
    MadeCall before (if word c.args 2=1 then 0 else 19) (fun args =>
      args.arg1=a.fd.signExtend 64 ∧ args.arg2=(if word c.args 2=1 then a.buf else vector c) ∧
      args.arg3=(if word c.args 2=1 then 1024 else 2) ∧ Spec.Llama2c.ttyArgsOk (if word c.args 2=1 then 0 else 19) args=true) ∧
    file.file.openFile=a.source.file.file.openFile ∧ file.file.file=a.source.file.file.file ∧ file.file.entry=a.source.file.file.entry ∧
    KernelResult file a.buf a.size a.pages raw out ∧ PhaseChanged out m tid

abbrev Logged (a : Activation) := LoggedFrom a (prepared a.caller a.buf)

structure Ready (a : Activation) : Prop where
  input : Input a.caller a.buf a.fd
  layout : NullCallback.Layout a.caller a.buf
  scratch : Scratch a.caller a.buf
  ret : a.caller.Returnable
  quiet : CurrentQuiet a.caller.mem
  unarmed : NoArmedTimer a.caller.mem
  handler : ∀ t, a.caller.mem.current=some t → ¬HandlerAt a.caller.mem t (retPC (mode a.caller))
  process : ∀ tid, a.caller.mem.current=some tid → FaultProcess a.caller.mem tid
  low : VectorNull.LowPages (Memory.space a.caller.mem)

noncomputable def spec : CallsSpec true where
  faultMap := some instrs.knows
  Ctx := Activation
  pre a v m := a.caller.Holds v m ∧ Ready a
  post a o rs := a.caller.Returns o ∧ o.values[22]=a.caller.args[22] ∧
    ∃ tid raw m v, Logged a tid rs raw m ∧ ¬ 0<raw.toInt ∧ ReadFile.Returned a.caller a.buf raw v m o
  fault _ a tid u rs := ∃ raw m v, Logged a tid rs raw m ∧ 0<raw.toInt ∧ word a.caller.args 2=1 ∧
    word v 0=raw ∧ word v 4=a.caller.rsp-56 ∧ ScalarFault.LastByte u (memLoad m a.buf 8) ∧
    u.cursor.store=ScalarFault.consumed (ReadReply.spilled true v m) (word a.caller.args 7) a.buf raw

private noncomputable abbrev siteThread (s : Bool) (v : Regs) (m : KernelData) (frames : List (Frame KernelData)) :
    Thread KernelData := ⟨"__stdio_read",siteId s,0,⟨v,(if s then Fn.__stdio_read.b9 else Fn.__stdio_read.b3) place___stdio_read,m⟩,frames⟩

private theorem siteThread_eq (s : Bool) (v : Regs) (m : KernelData) (frames : List (Frame KernelData)) :
    atSite s v m frames=siteThread s v m frames := by cases s <;> rfl

namespace Timer

structure Ready (a : Activation) : Prop where
  input : Input a.caller a.buf a.fd
  layout : NullCallback.Layout a.caller a.buf
  scratch : Scratch a.caller a.buf
  ret : a.caller.Returnable
  quiet : CurrentQuiet a.caller.mem
  handler : ∀ t, a.caller.mem.current=some t → ¬HandlerAt a.caller.mem t (retPC (mode a.caller))
  process : ∀ tid, a.caller.mem.current=some tid → FaultProcess a.caller.mem tid
  low : VectorNull.LowPages (Memory.space a.caller.mem)

def PostFrom (a : Activation) (start : KernelData) (o : CFG.Output Value KernelData Reg.count) (rs : Log) : Prop :=
  a.caller.Returns o ∧ o.values[22]=a.caller.args[22] ∧
    ∃ tid raw m v, LoggedFrom a start tid rs raw m ∧ ¬ 0<raw.toInt ∧ ReadFile.Returned a.caller a.buf raw v m o

noncomputable def spec : CallsSpec true where
  faultMap := some instrs.knows
  Ctx := Activation
  pre a v m := a.caller.Holds v m ∧ Ready a
  post a o rs := ∃ start nominal, TimersExpired (prepared a.caller a.buf) start ∧ PostFrom a start nominal rs ∧
    TimersExpired nominal.store o.store ∧ o = {nominal with store := o.store}
  fault _ a tid u rs := ∃ start, TimersExpired (prepared a.caller a.buf) start ∧ ∃ raw m v,
    LoggedFrom a start tid rs raw m ∧ 0<raw.toInt ∧ word a.caller.args 2=1 ∧ word v 0=raw ∧
    word v 4=a.caller.rsp-56 ∧ ScalarFault.LastByte u (memLoad m a.buf 8) ∧
    TimersExpired (ScalarFault.consumed (ReadReply.spilled true v m) (word a.caller.args 7) a.buf raw) u.cursor.store

set_option maxRecDepth 8192 in
theorem budget : ∀ limit, CallsBudgetAt image "__stdio_read" spec limit 60 := by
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
  have atCall : CallsSegment L tid obs (CallsEnd (K:=K) image spec a s tid obs acc) (36+2) acc (siteThread scalar x mem s) := by
    apply CallsInvariant.inlineSyscall (syscallSite scalar) (·=regs)
    · intro k expired
      exact ⟨regs,rfl,KernelStep.instruction (syscallSite scalar) (sys k)⟩
    · intro raw same y captured k call
      subst raw
      have elapsed : TimersExpired mem k := call.ready
      have operands : Request c a.buf a.fd (word c.args 2=1) captured := by
        simpa only [scalar,mode,decide_eq_true_eq] using capture scalar h.input request call.number call.live
      have cur := elapsed.memory.2.2.1.symm.trans (call.phase.current.symm.trans call.pending.current)
      have old : c.mem.current=some tid := by change (prepared c a.buf).current=_ at cur; rwa [eq] at cur
      obtain ⟨e,opened,inode,entry⟩ := a.source.pendingAfter h.input elapsed call.phase call.pending.current
      have handler : ¬HandlerAt y.machine.external tid (retPC scalar) := by
        intro bad; have prev := (expiredHandler elapsed).mp (call.phase.handlerAt.mp bad)
        change HandlerAt (prepared c a.buf) tid _ at prev; rw [eq] at prev
        exact h.handler tid old prev
      let effect := KernelResult e.file a.buf a.size a.pages
      have restart (raw out) (eff : effect raw out) : Errno.restartCode? raw = none := by
        cases eff.data with
        | error err => cases err <;> decide
        | copied _ _ req _ _ _ _ _ => exact restartCode?_ofNat (Nat.le_trans req e.small)
      have qNow := call.phase.currentQuiet (expiredCurrentQuiet elapsed quiet)
      have spaceReturn (raw out) (eff : effect raw out) := eff.spaceReturn call.pending.current e.right.writable
      have prog := Basic.Space.replyEvery_space call.agrees call.pending call.alone effect qNow rfl
        (e.every operands) spaceReturn restart (fun _ _ eff => Nat.le_of_eq eff.data.armedCount_eq)
        (e.witness operands) (syscallSite scalar).func (retBlock scalar) (retAddress scalar) handler
      refine ⟨prog,?_⟩
      intro answers z u step running
      rcases e.every operands answers with ⟨err, bad⟩ | ⟨raw, out, eff, ran⟩
      · have rejected := call.pending.reply_input (K := K) qNow bad
        rw [rejected] at step; contradiction
      · have kept := spaceReturn raw out eff
        obtain ⟨scope, z', registers, resume⟩ := Basic.Space.reply_space_ok call.agrees call.pending qNow rfl ran
          (restart raw out eff) kept (syscallSite scalar).func (retBlock scalar) (retAddress scalar) handler
        cases resume.step.symm.trans step
        have same := running.thread_eq resume.running; subst u
        obtain ⟨task,ref,found,num,args⟩ := call.pending.madeCall
        have allowed := operands.allowed
        rw [operands.nr] at allowed
        have actual : (if word c.args 2=1 then (0 : Ptr) else 19).toNat=(if word c.args 2=1 then 0 else 19) := by
          split <;> rfl
        rw [actual] at allowed
        have log : LoggedFrom a k tid [(y.machine,.reply answers)] raw z.machine.external := by
          refine ⟨y.machine,answers,out,e.file,rfl,call.pending.current,call.phase,⟨task,ref,found,num.trans operands.nr,?_⟩,
            opened,inode,entry,eff,resume.store⟩
          rw [args]; exact ⟨operands.descriptor,operands.base,operands.length,allowed⟩
        have across := Across.of_dataAfter elapsed call.phase call.pending.current eff.data resume.store
        obtain ⟨ax,save,bp,dest⟩ := returned operands registers
        have loc (loc : ExpiryLocalImage image) := loc "__stdio_read" _ (replyId scalar) _ (syscallSite scalar).func (retBlock scalar)
        by_cases pos : 0<raw.toInt
        · have one := eff.scalarOnly pos
          have isScalar : scalar=true := decide_eq_true one
          -- PendingCall identifies the actual captured context. Its GPRs have their architectural width.
          obtain ⟨_,entry,_,_,_,_,completed⟩ := call.pending.entry
          have typed (i : Nat) (hi : i<16) (nonzero : i≠0) (nrcx : i≠1) (nr11 : i≠11) :
              (scope[i]'(by unfold Reg.count; omega)).width=64 := by
            have saved := (completed raw).2.2.2 i (by unfold Reg.count; omega) nonzero nrcx nr11
            rw [registers.2 i (by unfold Reg.count; omega) nonzero nrcx nr11,←saved,argsOf_complete_gpr entry raw i hi]
          have r12 : scope[12]=⟨64,0⟩ := (Represented.wordValue (typed 12 (by decide) (by decide) (by decide) (by decide))).trans
            (congrArg (Value.mk 64) (dest.trans a.source.null))
          have bp1 : scope[5]=⟨64,1⟩ := (Represented.wordValue (typed 5 (by decide) (by decide) (by decide) (by decide))).trans
            (congrArg (Value.mk 64) (bp.trans one))
          obtain ⟨u,⟨d,hd,run⟩,last,stack,mem,stuck⟩ := ScalarFault.resumeAfter scope z.machine.external s a.buf
            (ax ▸ pos) r12 bp1 (resumeRoom h.layout h.input across save one)
          have fr1 : KeptBytes z.machine.external (ReadReply.spilled true scope z.machine.external) [(word scope 4-8,8)] :=
            KeptBytes.store ..
          have fr2 := KeptBytes.store (ReadReply.spilled true scope z.machine.external) (word scope 3+8)
            ((word scope 0+a.buf) ++ a.buf)
          have fr3 : KeptBytes (ScalarFault.cursorPair (ReadReply.spilled true scope z.machine.external)
            (word scope 3) a.buf (word scope 0)) (ScalarFault.consumed (ReadReply.spilled true scope z.machine.external)
            (word scope 3) a.buf (word scope 0)) [(word scope 3+8,8)] := KeptBytes.store ..
          have fr := (fr1.trans fr2).trans fr3
          obtain ⟨back,eq⟩ := fr.eq
          have eq' : u.cursor.store={z.machine.external with backing:=back} := mem.trans eq
          have task : CallsTaskEntry u.cursor.store tid := (show CallsTaskEntry z.machine.external tid from
            ⟨resume.running.1,resume.onlyTask kept.tasks call.alone⟩).of_tasks (by rw [eq']) (by rw [eq'])
          have hole : (Memory.space u.cursor.store).mappingAt? 0=none := by
            rw [mem,fr.space,across.space]; exact h.layout.hole
          have entered := (((h.process tid old).kept (frame c a.buf)).afterTimers elapsed).phase call.phase
          have procOut : FaultProcess out tid := by
            cases eff.data with
            | error _ => exact entered
            | copied count mid _ _ _ writes _ _ => exact (entered.kept writes).ofTables rfl rfl rfl rfl
          have process := (procOut.phase resume.store).kept fr
          have low : VectorNull.LowPages (Memory.space u.cursor.store) := by
            rw [mem,fr.space,across.space]; exact h.low
          have finish_ : CallsSegment L tid obs (CallsEnd (K:=K) image spec a s tid obs acc) 0
              (acc++obs y.machine (.reply answers)) u := by
            apply CallReturn.afterExpiries
            intro actual after
            have view : Memory.space actual = Memory.space u.cursor.store := congrArg (·.getD {}) after.memory.1
            have holeAt : (Memory.space actual).mappingAt? 0=none := view ▸ hole
            have lastAt : ScalarFault.LastByte (u.withStore actual) (memLoad z.machine.external a.buf 8) :=
              ⟨last.pc,last.fn,last.label,last.index,last.r12,last.rbp,last.al⟩
            have ops := Represented.scalar lastAt.fn lastAt.label lastAt.index lastAt.r12 lastAt.rbp holeAt
            obtain ⟨cert⟩ := ScalarFault.certificate lastAt (Represented.wordAt ops.1.1)
              (Represented.wordAt ops.1.2) (stuck _ holeAt) holeAt (after.memory.2.2.1.trans task.current)
              ((show FaultProcess u.cursor.store tid from mem ▸ process).afterTimers after) (view ▸ low)
            apply CallsEnd.of_representedStoreFault rfl cert (rs:=[(y.machine,.reply answers)])
            · refine ⟨k,elapsed,raw,z.machine.external,scope,log,pos,one,ax,save.sp,lastAt,?_⟩
              exact (by rw [mem,save.file,ax] at after; exact after)
            · simp [callsObserved]
          rw [isScalar] at loc ⊢
          exact (CallsInvariant.steps loc run finish_).mono (by omega)
        · obtain ⟨o,path,abi,stopped⟩ := NullCallback.zero (s:=scalar) h.layout h.input across h.scratch save h.ret
            (ax ▸ eff.data.nonpositive e.small pos)
          have entered : Thread.enter image "__stdio_read" (replyId scalar) scope z.machine.external [] =
              some (ReadReply.fromKernel scalar scope z.machine.external) := by
            rw [Thread.enter_of_func (syscallSite scalar).func]; cases scalar <;> rfl
          have df := (Direction.within (by decide) entered path).trans
            ((registers.2 22 (by decide) (by decide) (by decide) (by decide)).trans operands.direction)
          apply CallReturn.segmentReturning (L:=L) (tid:=tid) (obs:=obs) (path.mono (by decide : 32≤36)) rfl s loc
          intro next final times returned_
          apply CallsEnd.of_returnThread (rs:=[(y.machine,.reply answers)]) returned_
          · exact ⟨k,o,elapsed,⟨abi,df,tid,raw,z.machine.external,scope,log,pos,ax,save.sp,congrArg Prod.fst save.controls,(ite_eq_right pos).symm ▸ stopped⟩,times,rfl⟩
          · simp [callsObserved]
  exact (CallsInvariant.steps (fun loc => loc.enterFn enter) path atCall).mono (by omega)

theorem contract : SatisfiesCalls image "__stdio_read" spec := fun lim => ⟨60,budget lim⟩

end Timer

private theorem loggedQuiet {a tid rs raw m} (h : Logged a tid rs raw m)
    (preparedQuiet : NoArmedTimer (prepared a.caller a.buf)) : NoArmedTimer m := by
  obtain ⟨_,_,_,_,_,_,ph,_,_,_,_,eff,back⟩ := h
  exact back.noArmedTimer (eff.data.unarmed (ph.noArmedTimer preparedQuiet))

private theorem keptQuiet {m k W} (h : KeptBytes m k W) (before : NoArmedTimer m) : NoArmedTimer k := by
  obtain ⟨_,rfl⟩ := h.eq
  exact before

set_option maxRecDepth 8192 in
/-- The legacy unarmed contract specializes the same native game. -/
theorem budget : ∀ limit, CallsBudgetAt image "__stdio_read" spec limit 60 := by
  rintro limit a v m bound ⟨caller,h⟩ frames
  change Activation at a
  have ready : Timer.Ready a := ⟨h.input,h.layout,h.scratch,h.ret,h.quiet,h.handler,h.process,h.low⟩
  have quiet := keptQuiet (frame a.caller a.buf) h.unarmed
  obtain ⟨t,en,play⟩ := Timer.budget limit a v m bound ⟨caller,ready⟩ frames
  refine ⟨t,en,?_⟩
  intro K L tid cur only α obs acc
  apply Calls.mapEnd (play K L tid cur only α obs acc)
  rintro log u ((⟨F,o,rs,fn_,last,stack,ret,post,history⟩ | ⟨_,_,impossible,_⟩) | ⟨cert,rs,fault,history⟩)
  · obtain ⟨k,nominal,elapsed,post,after,out⟩ := post
    obtain rfl := CallReturn.expiry_eq quiet elapsed
    obtain ⟨abi,df,who,raw,actual,z,logged,nonpos,returned⟩ := post
    have phases := logged
    obtain ⟨_,_,_,_,_,current,ph,_,_,_,_,eff,back⟩ := phases
    obtain ⟨_,kept,_⟩ := returned.writes h.scratch (Across.of_data ph current eff.data back)
    have same := CallReturn.expiry_eq (keptQuiet kept (loggedQuiet logged quiet)) after
    have eq : o = nominal := by rw [out,same]
    cases eq
    exact CallsEnd.of_returnThread ⟨F,fn_,last,stack,ret⟩ ⟨abi,df,who,raw,actual,z,logged,nonpos,returned⟩ history
  · exact impossible.elim
  · obtain ⟨k,elapsed,raw,actual,v,logged,pos,size,ax,sp,last,after⟩ := fault
    obtain rfl := CallReturn.expiry_eq quiet elapsed
    have spill : KeptBytes actual (ReadReply.spilled true v actual) [(word v 4-8,8)] := KeptBytes.store ..
    have cursors : KeptBytes _ (ScalarFault.cursorPair (ReadReply.spilled true v actual) (word a.caller.args 7) a.buf raw)
        [(word a.caller.args 7+8,16)] := KeptBytes.store ..
    have used : KeptBytes _ (ScalarFault.consumed (ReadReply.spilled true v actual) (word a.caller.args 7) a.buf raw)
        [(word a.caller.args 7+8,8)] := KeptBytes.store ..
    have same := CallReturn.expiry_eq (keptQuiet ((spill.trans cursors).trans used) (loggedQuiet logged quiet)) after
    exact .inr ⟨cert,rs,⟨raw,actual,v,logged,pos,size,ax,sp,last,same⟩,history⟩

theorem contract : SatisfiesCalls image "__stdio_read" spec := fun lim => ⟨60,budget lim⟩

end ProvableZdr.Llama2c.BuildTokenizer.NullCallback
