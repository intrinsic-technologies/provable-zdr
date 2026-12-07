import ProvableZdr.Llama2c.Musl.Stdio.SeekCall
import ProvableZdr.Llama2c.Musl.Stdio.TimerFrame
import ProvableZdr.Llama2c.Musl.Stdio.SeekSite

namespace ProvableZdr.Llama2c.Musl.Stdio.Seek.Timer
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM Img

structure Ready (a : Activation) : Prop where
  read : Readable a.caller.mem (word a.caller.args 7 + 120) 4
  fd : field a.caller.mem (word a.caller.args 7) 120 32 = 3
  offset : word a.caller.args 6 = 0
  whence : (word a.caller.args 2).setWidth 32 = 1 ∨ (word a.caller.args 2).setWidth 32 = 2
  ret : a.caller.Returnable
  quiet : CurrentQuiet a.caller.mem
  handler : ∀ tid, a.caller.mem.current = some tid → ¬HandlerAt a.caller.mem tid 0x410a6f
  kvm : NoKvm a.caller.mem


def afterExpiry {k m} (d : Description k) (e : TimersExpired k m) : Description m :=
  let tables := (expiredSelection e).1
  let tree := (expiredFileFrame e).1
  { table := d.table, selected := tables.trans d.selected
    file := { d.file with
      openFilePresent := expiredRegular e d.file.openFilePresent d.file.targetIsFile
      metadataPresent := by rw [tree]; exact d.file.metadataPresent }
    descriptor := d.descriptor, ordinary := d.ordinary, regular := d.regular
    tmpfs := d.tmpfs, maximum := d.maximum, size := d.size, contents := by
      change (m.fileSystem.contents.get? d.file.file).bind FileContents.size? = _
      rw [tree]; exact d.contents
    sizeBound := d.sizeBound, offsetBound := d.offsetBound }

def Post (a : Activation) (o : CFG.Output Value KernelData Reg.count) (rs : List (KernelState × Decision)) : Prop :=
  a.caller.Returns o ∧ o.store.currentSpace? = a.caller.mem.currentSpace? ∧ o.store.backing = a.caller.mem.backing ∧
  ∃ (before : KernelState) (tid : Tid) (args : RawArguments) (start : KernelData) (e : TimersExpired a.caller.mem start) (p : PhaseChanged start before.external tid)
    (cur : start.current = some tid), rs = [(before,.reply [])] ∧ MadeCall before 8 (· = args) ∧
    args.arg1 = 3 ∧ args.arg2 = 0 ∧ args.arg3 = ((word a.caller.args 2).setWidth 32).signExtend 64 ∧
    Spec.Llama2c.ttyArgsOk 8 args = true ∧ word o.values 0 = BitVec.ofNat 64 (position a.desc args.arg3) ∧
    ∃ resumed, PhaseChanged (resulting ((afterExpiry a.desc e).afterPhase p cur) args.arg3) resumed tid ∧ TimersExpired resumed o.store

def spec : CallsSpec true where
  Ctx := Activation
  pre a v m := a.caller.Holds v m ∧ Ready a
  post a o rs := Post a o rs ∧ o.values[22]=a.caller.args[22]

theorem budget : ∀ limit, CallsBudgetAt image "__stdio_seek" spec limit 23 := by
  intro limit a v m _ hp s
  obtain ⟨⟨rfl,rfl⟩,h⟩ := hp
  obtain ⟨t,x,regs,enter,⟨n,bound,path⟩,sys,nr,arg1,arg2,arg3,mode,keep,dfReq⟩ :=
    requestAtDF a.caller.args a.caller.mem s h.read h.fd h.offset h.whence
  refine ⟨t,enter,?_⟩
  intro K L tid _ _ α obs acc
  have site : CallsSegment L tid obs (CallsEnd (K:=K) image spec a s tid obs acc) (16+2) acc
      (callee 1 Fn.__lseek.b1 x a.caller.mem s) := by
    apply CallsInvariant.inlineSyscall syscallSite (· = regs)
    · intro k expired
      rw [Thread.blockStep_enter lookup___lseek, Fn.__lseek.b1_eval, Thread.transfer_call_sys] at sys
      cases sys
      refine ⟨_,rfl,KernelStep.instruction syscallSite ?_⟩
      change (callee 1 Fn.__lseek.b1 x k s).blockStep image = .kernel _ k _
      rw [Thread.blockStep_enter lookup___lseek, Fn.__lseek.b1_eval, Thread.transfer_call_sys]
    · intro raw eq y captured k call
      subst raw
      have elapsed : TimersExpired a.caller.mem k := call.ready
      obtain ⟨fd,off,wh,kept⟩ := capture call.live
      have dfCap := call.live 22 (by decide) (by decide)
      have num := call.number.trans nr
      have first := call.phase.current.symm.trans call.pending.current
      let d := (afterExpiry a.desc elapsed).afterPhase call.phase first
      let args := callArguments captured
      let result := BitVec.ofNat 64 (position d args.arg3)
      let out := resulting d args.arg3
      have wmode : args.arg3 = 1 ∨ args.arg3 = 2 := wh ▸ mode
      have all := dispatch d args (fd.trans arg1) (off.trans arg2) wmode (call.phase.noKvm (expiredNoKvm elapsed h.kvm))
      have yes : Syscalls.execute y.machine.external 8 args [] profileCpu = .ok ⟨.returns result,out,[]⟩ :=
        (all [] profileCpu).trans (ite_eq_left rfl)
      have every (answers : List Answer) :
          (∃ err, Syscalls.execute y.machine.external 8 args answers profileCpu = .error (.input err)) ∨
          ∃ val m, (val = result ∧ m = out) ∧ Syscalls.execute y.machine.external 8 args answers profileCpu = .ok ⟨.returns val,m,[]⟩ := by
        cases answers with
        | nil => exact .inr ⟨_,_,⟨rfl,rfl⟩,yes⟩
        | cons ans rest => exact .inl ⟨.extra,(all _ _).trans (ite_eq_right (by simp))⟩
      obtain ⟨cur,tasks,spaces,bytes,processes,selected⟩ := resultingMemory d args.arg3
      have keptMem := And.intro cur (And.intro tasks (And.intro spaces (CodeKept.of_backing (code := image.code) bytes)))
      have posBound : position d args.arg3 ≤ Spec.Llama2c.maxLfsFileSize := by
        unfold position
        split
        · exact d.offsetBound
        · exact d.sizeBound
      have restart : Errno.restartCode? result = none := by
        apply restartCode?_eq_none_of_lt
        change (position d args.arg3) % 2^64 < 2^64 - 516
        unfold Spec.Llama2c.maxLfsFileSize at posBound
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      have count := resultingCount d args.arg3
      have quiet := call.phase.currentQuiet (expiredCurrentQuiet elapsed h.quiet)
      have handler : ¬HandlerAt y.machine.external tid 0x410a6f := fun e => h.handler tid (elapsed.memory.2.2.1.symm.trans first) ((expiredHandler elapsed).mp (call.phase.handlerAt.mp e))
      have prog := replyEvery_of_memory call.agrees call.pending call.alone (fun val m => val = result ∧ m = out)
        quiet num every (fun _ _ ⟨_,eq⟩ => eq ▸ keptMem) (fun _ _ ⟨_,eq⟩ => eq ▸ processes)
        (fun _ _ eff => by rw [eff.1]; exact restart) (fun _ _ ⟨_,eq⟩ => eq ▸ Nat.le_of_eq count) ⟨[],_,_,⟨rfl,rfl⟩,yes⟩
        lookup___lseek (by rfl) resumeAddress handler
      refine ⟨prog,?_⟩
      intro answers z u step running
      cases answers with
      | cons ans rest =>
        have bad := call.pending.reply_input (K:=K) quiet (err:=.extra) (by
          rw [num]; exact (all (ans::rest) profileCpu).trans (ite_eq_right (by simp)))
        rw [bad] at step; contradiction
      | nil =>
        obtain ⟨scope,z',returned,resume⟩ := call.pending.reply_memory_ok call.agrees quiet num yes
          keptMem processes restart lookup___lseek (by rfl) resumeAddress handler
        cases resume.step.symm.trans step
        have same := running.thread_eq resume.running; subst u
        have pre := call.phase.memory first
        have postMem := resume.store.memory (cur.trans call.pending.current)
        have view := (postMem.1.trans selected).trans (pre.1.trans elapsed.memory.1)
        have backing := (postMem.2.trans bytes).trans (pre.2.trans elapsed.memory.2.1)
        have rawResult : word scope 0 = result := congrArg (Value.get 64) returned.1
        have good : ¬Musl.ErrorResult (word scope 0) := rawResult ▸ position_ok d args.arg3
        obtain ⟨o,steps,abi,value,store⟩ := finish a.caller scope z.machine.external
          ((keep.trans kept).trans (KernelStep.returned_keeps returned)) view backing h.ret good
        obtain ⟨task,e,found,nr',arg⟩ := call.pending.madeCall
        have made : MadeCall y.machine 8 (· = args) := ⟨task,e,found,nr'.trans num,arg⟩
        have allowed : Spec.Llama2c.ttyArgsOk 8 args = true := by
          change (args.arg1 == 3 && args.arg2 == 0 && (args.arg3 == 1 || args.arg3 == 2)) = true
          rcases wmode with w|w <;> rw [fd.trans arg1,off.trans arg2,w] <;> decide
        have dfOut : o.values[22]=a.caller.args[22] :=
          (Direction.within (f:="__lseek") (b:=2) (by decide) (by rw [Thread.enter_of_func lookup___lseek]; rfl) steps).trans
            ((returned.2 22 (by decide) (by decide) (by decide) (by decide)).trans (dfCap.trans dfReq))
        apply CallReturn.segmentReturning steps rfl s (fun loc => loc "__lseek" _ 2 _ lookup___lseek rfl)
        intro x actual hist ending
        apply CallsEnd.of_returnThread (rs:=[(y.machine,.reply [])]) ending
        · exact ⟨⟨abi,hist.memory.1.trans (store ▸ view),hist.memory.2.1.trans (store ▸ backing),y.machine,tid,args,k,elapsed,call.phase,first,rfl,made,
            fd.trans arg1,off.trans arg2,wh.trans arg3,allowed,value.trans rawResult,_,store ▸ resume.store,hist⟩,dfOut⟩
        · simp [callsObserved]
  exact (CallsInvariant.steps (fun loc => loc.enterFn enter) path site).mono (by omega)

theorem contract : SatisfiesCalls image "__stdio_seek" spec := fun limit => ⟨23,budget limit⟩

end ProvableZdr.Llama2c.Musl.Stdio.Seek.Timer
