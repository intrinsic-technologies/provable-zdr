import ProvableZdr.Llama2c.Musl.Stdio.Direction
import ProvableZdr.Llama2c.Musl.Stdio.MarkerEntry

namespace ProvableZdr.Llama2c.Musl.Stdio.ReadMarker
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM Img

def Post (a : Activation) (o : CFG.Output Value KernelData Reg.count) (rs : List (KernelState × Decision)) : Prop :=
  a.caller.Returns o ∧ word o.values 0 = 0 ∧
  memLoad o.store stdin 32 = memLoad a.caller.mem stdin 32 ||| 16 ∧ o.store.tty? a.id = some (advance a.tty) ∧
  (advance a.tty).remainingInput = a.tail ∧ o.values[22] = a.caller.args[22] ∧ ∃ (before : KernelState) (tid : Tid) (resumed : KernelData) (v : Regs),
    rs = [(before,.reply [])] ∧ before.external.current = some tid ∧ word v 4 = a.caller.rsp-56 ∧ PhaseChanged (prepared a) before.external tid ∧
    MadeCall before 0 (fun args => args.arg1 = 0 ∧ args.arg2 = buffer ∧ args.arg3 = 1024 ∧ Spec.Llama2c.ttyArgsOk 0 args = true) ∧
    PhaseChanged (before.external.modifyTty a.id (fun _ => advance a.tty)) resumed tid ∧
    o.store = memStore (ReadReply.spilled true v resumed) stdin (memLoad a.caller.mem stdin 32 ||| 16)

def spec : CallsSpec true where
  Ctx := Activation
  pre a v m := a.caller.Holds v m ∧ Ready a
  post := Post

private theorem flags {a k tid} (h : Ready a) (phase : PhaseChanged (prepared a) k tid)
    (first : (prepared a).current = some tid) : memLoad k stdin 32 = memLoad a.caller.mem stdin 32 := by
  obtain ⟨sel,backing⟩ := phase.memory first
  apply (Musl.memLoad_of_memory sel backing stdin 32).trans
  apply (ReadRequest.frame a.caller buffer).load (n := 32) (by decide)
  intro p hp
  obtain ⟨pair,_,rfl⟩ := List.mem_map.mp hp
  have apart := h.input.file.apartFrame (h.input.separate pair.1) 0 4 (by decide) (by decide)
  simpa [h.stdinFile] using apart.symm

set_option maxRecDepth 8192 in
theorem budget : ∀ limit, CallsBudgetAt image "__stdio_read" spec limit 56 := by
  intro limit a v m _ hp s
  obtain ⟨⟨rfl,rfl⟩,h⟩ := hp
  obtain ⟨t,x,regs,enter,⟨n,bound,path⟩,sys,req⟩ := ReadRequest.requestAt a.caller buffer 0 s h.input
  rw [decide_eq_true h.one] at path sys
  rw [ite_eq_left h.one] at sys
  have capturedReq : ReadRequest.Request a.caller buffer 0 (true = true) regs := by
    simpa only [h.one,eq_self] using req
  refine ⟨t,enter,?_⟩
  intro K L tid _ _ α obs acc
  have site : CallsSegment L tid obs (CallsEnd (K:=K) image spec a s tid obs acc) (32+2) acc
      (ReadRequest.atSite true x (prepared a) s) := by
    apply CallsInvariant.inlineSyscall (ReadRequest.syscallSite true) (· = regs)
    · intro k expired
      obtain rfl := CallReturn.expiry_eq h.scratch expired
      exact ⟨regs,rfl,KernelStep.instruction (ReadRequest.syscallSite true) sys⟩
    · intro raw eq y v k call
      subst raw
      obtain rfl := CallReturn.expiry_eq h.scratch call.ready
      have req' := ReadRequest.capture true h.input capturedReq call.number call.live
      have request : ReadRequest.Request a.caller buffer 0 True v := by simpa only [eq_self] using req'
      have pre := h.pending call.phase call.pending.current request
      obtain ⟨f,fd⟩ := pre.fd
      let before := y.machine.external
      let out := before.modifyTty a.id (fun _ => advance a.tty)
      let args := callArguments v
      have num : callNumber v = 0 := request.nr
      have size : args.arg3 = 1024 := request.length
      have addr : args.arg2 = buffer := request.base
      have range : AddressSpace.isUserRange args.arg2.toNat args.arg3.toNat = true := by rw [addr,size]; decide
      have all := execute pre.read fd pre.seen h.canon h.queue range
      have yes : Syscalls.execute before 0 args [] profileCpu = .ok ⟨.returns 0,out,[]⟩ :=
        (all [] profileCpu).trans (ite_eq_left rfl)
      have every (ans : List Answer) :
          (∃ err, Syscalls.execute before 0 args ans profileCpu = .error (.input err)) ∨
          ∃ value m, (value = 0 ∧ m = out) ∧ Syscalls.execute before 0 args ans profileCpu = .ok ⟨.returns value,m,[]⟩ := by
        cases ans with
        | nil => exact .inr ⟨_,_,⟨rfl,rfl⟩,yes⟩
        | cons hd tl => exact .inl ⟨.extra,(all _ _).trans (ite_eq_right (by simp))⟩
      have site := ReadRequest.syscallSite true
      have next : image.blockAddr "__stdio_read" 10 = some 0x40efbf :=
        Image.ofList_blockAddr (code := code) namesNodup (e := ⟨Fn.__stdio_read.fn,place___stdio_read⟩)
          (i := entries.findIdx (fun e => e.fn.name == "__stdio_read")) rfl 10
      have mem : out.current = before.current ∧ out.tasks = before.tasks ∧ out.spaces = before.spaces ∧
          CodeKept before out image.code := ⟨rfl,rfl,rfl,CodeKept.of_backing rfl⟩
      have quiet : NoArmedTimer out := pre.noTimer
      have prog := replyEvery_of_memory call.agrees call.pending call.alone (fun val m => val = 0 ∧ m = out)
        pre.quiet num every (fun _ _ ⟨_,eq⟩ => eq ▸ mem) (fun _ _ ⟨_,eq⟩ => eq ▸ rfl)
        (fun _ _ eff => by rw [eff.1]; rfl) (fun _ _ ⟨_,eq⟩ => eq ▸ Nat.le_refl _) ⟨[],_,_,⟨rfl,rfl⟩,yes⟩ site.func (by rfl) next pre.handler
      refine ⟨prog,?_⟩
      intro ans z u step running
      cases ans with
      | cons hd tl =>
        have bad := call.pending.reply_input (K:=K) pre.quiet (err:=.extra) (by rw [num]; exact (all (hd::tl) profileCpu).trans (ite_eq_right (by simp)))
        rw [bad] at step; contradiction
      | nil =>
        obtain ⟨scope,z',ret,resume⟩ := call.pending.reply_memory_ok call.agrees pre.quiet num yes mem rfl rfl
          site.func (by rfl) next pre.handler
        cases resume.step.symm.trans step
        have same := running.thread_eq resume.running; subst u
        have after := resume.store.memory call.pending.current
        obtain ⟨o,path,abi,zero,flag,_,tty,store⟩ := binary_eof (m := y.machine.external) [] request ret after.1 after.2 pre.stack
        have steps : ExecWithin image 32 (ReadReply.fromKernel true scope z.machine.external) o := path
        have beforeFlags := flags h call.phase (call.phase.current.symm.trans call.pending.current)
        rw [h.stdinFile,beforeFlags] at store flag
        have now := congrArg KernelData.ttys resume.store.eq_tasks
        have seen : out.tty? a.id = some (advance a.tty) := by
          change (before.ttys.modify a.id _)[a.id]? = _
          rw [Std.TreeMap.getElem?_modify_self,show before.ttys[a.id]? = some a.tty from pre.seen]; rfl
        have endTty : o.store.tty? a.id = some (advance a.tty) :=
          (congrArg (fun ts => ts.get? a.id) (tty.trans now)).trans seen
        obtain ⟨task,e,found,nr,arguments⟩ := call.pending.madeCall
        have made : MadeCall y.machine 0 (fun args => args.arg1 = 0 ∧ args.arg2 = buffer ∧ args.arg3 = 1024 ∧ Spec.Llama2c.ttyArgsOk 0 args = true) := by
          refine ⟨task,e,found,nr.trans num,?_⟩
          rw [arguments]; exact ⟨request.descriptor,addr,size,by simpa only [num,show (0 : BitVec 64).toNat = 0 by decide] using request.allowed⟩
        have entered : Thread.enter image "__stdio_read" 10 scope z.machine.external [] = some (ReadReply.fromKernel true scope z.machine.external) := by
          rw [Thread.enter_of_func site.func]; rfl
        have direction := (Direction.within (by decide) entered steps).trans
          ((ret.2 22 (by decide) (by decide) (by decide) (by decide)).trans request.direction)
        apply CallReturn.segment steps rfl s (resume.store.noArmedTimer quiet) (fun loc => loc "__stdio_read" _ 10 _ site.func rfl)
        intro x ending
        apply CallsEnd.of_returnThread (rs:=[(y.machine,.reply [])]) ending
        · exact ⟨abi,zero,flag,endTty,(read_marker h.canon h.queue (count := 0) pre.read.count).2,direction,
            y.machine,tid,z.machine.external,scope,rfl,call.pending.current,
            (congrArg (Value.get 64) (KernelStep.returned_keeps ret).2.1).trans request.sp,call.phase,made,resume.store,store⟩
        · simp [callsObserved]
  exact (CallsInvariant.steps (fun loc => loc.enterFn enter) path site).mono (by omega)

theorem contract : SatisfiesCalls image "__stdio_read" spec := fun limit => ⟨56,budget limit⟩

end ProvableZdr.Llama2c.Musl.Stdio.ReadMarker
