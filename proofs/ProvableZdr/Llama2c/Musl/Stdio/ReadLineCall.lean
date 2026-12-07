import ProvableZdr.Llama2c.Musl.Stdio.Direction
import ProvableZdr.Llama2c.Musl.Stdio.ReadLineEntry

namespace ProvableZdr.Llama2c.Musl.Stdio.ReadLine
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM Img

def Post (a : Activation) (o : CFG.Output Value KernelData Reg.count) (rs : List (KernelState × Decision)) : Prop :=
  a.caller.Returns o ∧ word o.values 0 = 1 ∧ memLoad o.store (ReadReply.lastByte a.caller) 8 = (a.bytes.headD 0).toBitVec ∧
  memLoad o.store (stdin+8) 64 = buffer+1 ∧ memLoad o.store (stdin+16) 64 = buffer+BitVec.ofNat 64 a.bytes.length ∧
  o.store.tty? a.id = some a.next ∧ a.next.remainingInput = a.tail ∧
  o.values[22] = a.caller.args[22] ∧ ∃ (before : KernelState) (tid : Tid) (resumed : KernelData) (b : BackingStore) (v : Regs),
    rs = [(before,.reply [])] ∧ MadeCall before 0 (fun args => args.arg1 = 0 ∧ args.arg2 = buffer ∧
      args.arg3 = 1024 ∧ Spec.Llama2c.ttyArgsOk 0 args = true) ∧
    Transfer a.caller tid a.id a.next a.bytes a.space before.external resumed b ∧ word v 4 = a.caller.rsp-56 ∧
    o.store = ReadReply.filled a.caller (ReadReply.spilled true v resumed) buffer (buffer+BitVec.ofNat 64 a.bytes.length)

def spec : CallsSpec true where
  Ctx := Activation
  pre a v m := a.caller.Holds v m ∧ Ready a
  post := Post

private theorem ttys (c : Call) (v : Regs) (m : KernelData) (ending : Ptr) :
    (ReadReply.filled c (ReadReply.spilled true v m) buffer ending).ttys = m.ttys := by
  have keep (k : KernelData) (p : Ptr) {n : Nat} (val : BitVec n) : (memStore k p val).ttys = k.ttys := by
    obtain ⟨_,eq⟩ := memStore_kernel_eq k p val; rw [eq]
  simp only [ReadReply.filled,ReadReply.spilled,keep]

set_option maxRecDepth 8192 in
/-- The complete data-bearing, scalar stdin callback on a prompt ending with
LF. This covers an empty prompt (the single LF) and every fitting suffix. -/
theorem budget : ∀ limit, CallsBudgetAt image "__stdio_read" spec limit 70 := by
  intro limit a v m _ hp s
  obtain ⟨⟨rfl,rfl⟩,h⟩ := hp
  obtain ⟨t,x,regs,enter,⟨n,bound,path⟩,sys,req⟩ := ReadRequest.requestAt a.caller buffer 0 s h.input
  rw [decide_eq_true h.one] at path sys
  rw [ite_eq_left h.one] at sys
  have capturedReq : ReadRequest.Request a.caller buffer 0 (true = true) regs := by
    simpa only [h.one,eq_self] using req
  refine ⟨t,enter,?_⟩
  intro K L tid _ _ α obs acc
  have site : CallsSegment L tid obs (CallsEnd (K:=K) image spec a s tid obs acc) (46+2) acc
      (ReadRequest.atSite true x (prepared a) s) := by
    apply CallsInvariant.inlineSyscall (ReadRequest.syscallSite true) (· = regs)
    · intro k expired
      obtain rfl := CallReturn.expiry_eq h.unarmedPrepared expired
      exact ⟨regs,rfl,KernelStep.instruction (ReadRequest.syscallSite true) sys⟩
    · intro raw eq y v k call
      subst raw
      obtain rfl := CallReturn.expiry_eq h.unarmedPrepared call.ready
      have request : ReadRequest.Request a.caller buffer 0 True v := by
        simpa only [eq_self] using ReadRequest.capture true h.input capturedReq call.number call.live
      have pending := h.pending call.phase call.pending.current request
      obtain ⟨f,fd⟩ := pending.descriptor
      let before := y.machine.external
      let count := BitVec.ofNat 64 a.bytes.length
      let args := callArguments v
      have number : callNumber v = 0 := request.nr
      have size : args.arg3 = 1024 := request.length
      have addr : args.arg2 = buffer := request.base
      obtain ⟨suffix,b,copy,all⟩ := execute pending.window fd pending.seen h.slave h.canon h.queue size addr h.fits pending.kvm
      let out := ({before with backing := b} : KernelData).modifyTty a.id (fun _ => a.next)
      have len : 0 < a.bytes.length ∧ a.bytes.length ≤ 1024 := by simpa [Activation.bytes] using h.fits
      have yes : Syscalls.execute before 0 args [] profileCpu = .ok ⟨.returns count,out,[]⟩ :=
        (all [] profileCpu).trans (ite_eq_left rfl)
      have every (ans : List Answer) :
          (∃ err, Syscalls.execute before 0 args ans profileCpu = .error (.input err)) ∨
          ∃ value m, (value = count ∧ m = out) ∧ Syscalls.execute before 0 args ans profileCpu = .ok ⟨.returns value,m,[]⟩ := by
        cases ans with
        | nil => exact .inr ⟨_,_,⟨rfl,rfl⟩,yes⟩
        | cons hd tl => exact .inl ⟨.extra,(all _ _).trans (ite_eq_right (by simp))⟩
      have syscall := ReadRequest.syscallSite true
      have next : image.blockAddr "__stdio_read" 10 = some 0x40efbf := by
        exact Image.ofList_blockAddr (code := code) namesNodup (e := ⟨Fn.__stdio_read.fn,place___stdio_read⟩)
          (i := entries.findIdx (fun e => e.fn.name == "__stdio_read")) rfl 10
      have mem : out.current = before.current ∧ out.tasks = before.tasks ∧ out.spaces = before.spaces ∧
          CodeKept before out image.code := ⟨rfl,rfl,rfl,pending.codeApart.codeKept len.2 copy⟩
      have restart : Errno.restartCode? count = none :=
        restartCode?_ofNat (Nat.le_trans len.2 (show 1024 ≤ Files.maxRwCount by decide))
      have quiet : NoArmedTimer out := pending.unarmed
      have prog := replyEvery_of_memory call.agrees call.pending call.alone (fun val m => val = count ∧ m = out)
        pending.quiet number every (fun _ _ ⟨_,eq⟩ => eq ▸ mem) (fun _ _ ⟨_,eq⟩ => eq ▸ rfl)
        (fun _ _ eff => by rw [eff.1]; exact restart) (fun _ _ ⟨_,eq⟩ => eq ▸ Nat.le_refl _) ⟨[],_,_,⟨rfl,rfl⟩,yes⟩ syscall.func (by rfl) next pending.handler
      refine ⟨prog,?_⟩
      intro ans z u step running
      cases ans with
      | cons hd tl =>
        have bad := call.pending.reply_input (K := K) pending.quiet (err := .extra)
          (by rw [number]; exact (all (hd::tl) profileCpu).trans (ite_eq_right (by simp)))
        rw [bad] at step; contradiction
      | nil =>
        obtain ⟨scope,z',ret,resume⟩ := call.pending.reply_memory_ok call.agrees pending.quiet number yes mem rfl restart
          syscall.func (by rfl) next pending.handler
        cases resume.step.symm.trans step
        have same := running.thread_eq resume.running; subst u
        have transfer : Transfer a.caller tid a.id a.next a.bytes a.space before z.machine.external b :=
          ⟨call.pending.current,call.phase,pending.window,copy,resume.store⟩
        obtain ⟨o,path,abi,rc,store,rpos,rend,byte⟩ := transfer.finish h.layout h.input h.ret h.one len request ret
        rw [h.stdinFile] at rpos rend
        have seen : out.tty? a.id = some a.next := by
          change (before.ttys.modify a.id _)[a.id]? = _
          rw [Std.TreeMap.getElem?_modify_self,show before.ttys[a.id]? = some a.terminal from pending.seen]; rfl
        have finalTty : o.store.tty? a.id = some a.next := by
          rw [store]
          have updated := congrArg KernelData.ttys resume.store.eq_tasks
          have final := (ttys a.caller scope z.machine.external (buffer+BitVec.ofNat 64 a.bytes.length)).trans updated
          exact (congrArg (fun ts => ts.get? a.id) final).trans seen
        obtain ⟨task,e,found,nr,arguments⟩ := call.pending.madeCall
        have made : MadeCall y.machine 0 (fun args => args.arg1 = 0 ∧ args.arg2 = buffer ∧ args.arg3 = 1024 ∧ Spec.Llama2c.ttyArgsOk 0 args = true) := by
          refine ⟨task,e,found,nr.trans number,?_⟩
          rw [arguments]; exact ⟨request.descriptor,addr,size,by simpa only [number,show (0 : BitVec 64).toNat = 0 by decide] using request.allowed⟩
        have entered : Thread.enter image "__stdio_read" 10 scope z.machine.external [] = some (ReadReply.fromKernel true scope z.machine.external) := by
          rw [Thread.enter_of_func syscall.func]; rfl
        have direction := (Direction.within (by decide) entered path).trans
          ((ret.2 22 (by decide) (by decide) (by decide) (by decide)).trans request.direction)
        apply CallReturn.segment path rfl s (resume.store.noArmedTimer quiet) (fun loc => loc "__stdio_read" _ 10 _ syscall.func rfl)
        intro x ending
        apply CallsEnd.of_returnThread (rs := [(y.machine,.reply [])]) ending
        · refine ⟨abi,rc,?_,rpos,rend,finalTty,suffix,direction,y.machine,tid,z.machine.external,b,scope,rfl,made,transfer,
            (congrArg (Value.get 64) (KernelStep.returned_keeps ret).2.1).trans request.sp,store⟩
          have head (xs : List UInt8) (positive : 0 < xs.length) : xs[0] = xs.headD 0 := by
            cases xs with
            | nil => contradiction
            | cons x xs => rfl
          exact byte.trans (congrArg UInt8.toBitVec (head a.bytes len.1))
        · simp [callsObserved]
  exact (CallsInvariant.steps (fun loc => loc.enterFn enter) path site).mono (by omega)

theorem contract : SatisfiesCalls image "__stdio_read" spec := fun limit => ⟨70,budget limit⟩

end ProvableZdr.Llama2c.Musl.Stdio.ReadLine
