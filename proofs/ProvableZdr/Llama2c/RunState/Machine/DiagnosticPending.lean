import ProvableZdr.Llama2c.RunState.Machine.MessageEffect
import ProvableZdr.Llama2c.RunState.Machine.MessageCall

namespace ProvableZdr.Llama2c.RunState.Machine
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM
open Img Spec Spec.Llama2c Composition Composition.CallLegs Llama2c.Main Llama2c.Main.Exit Musl.Stdio WriteRequest Llama2c.Calls LinuxUser.Syscalls

/-- A diagnostic writev can return through either stdio wrapper. Every
    accepted reply supplies both its pipe effect and the native postcondition
    to the continuation. Expiries debit the same running instruction bound. -/
theorem diagnosticPendingGameAlong {l : Launch} {writer : Call} {sp regs stack p len trailing suffix}
    (R : KernelState → Prop)
    (keep : ∀ {s t : KernelState} {d}, R s → Engine.step P s d = .next t [] → R t)
    (device : PipeDevice l) (input : Input writer 2) (source : Source writer sp)
    (scratch : Scratch writer) (env : PipeWrite.Environment writer 2 l.ports.sink)
    (lowRet : writer.ret.toNat < Memory.userLimit)
    (req : Request writer 2 (iovAddr writer) (iovCount writer) (buffered writer+count writer) regs)
    (vector : entries writer = ReadCheckpoint.diagnosticBuffers p len trailing) (short : len ≤ 22)
    (resume : ∀ {before y : LinuxUserProofs.VM.State image} {answers raw kernel w o},
      CallReturns instrs.lifting before answers l.tid "__stdio_write" 12 stack
        (Fn.__stdio_write.b12 place___stdio_write) kernel w y →
      PipeWrite.Post writer 2 l.ports.sink l.tid before.machine raw kernel y.machine.external w o →
      ExecWithin image 39 (WriteRequest.block 12 Fn.__stdio_write.b12 w y.machine.external []) o →
      TravelReady l y.machine → PipeFrame l y.machine → R y.machine → TerminalGame l y (suffix+armedCount y.machine.external))
    (budget : Nat) {x : LinuxUserProofs.VM.State image} {prior : KernelData}
    (ag : Agrees instrs.lifting x) (ready : TravelReady l x.machine) (pipes : PipeFrame l x.machine)
    (kernel : Concrete.KernelStore x.machine)
    (charge : (pipeBytes x.machine l.ports.sink).length + stdoutPending x.machine + len ≤ Llama2c.outMax)
    (pend : PendingCall x l.tid "__stdio_write" 11 12 stack regs)
    (times : TimersExpired (prepared writer) prior) (phase : PhaseChanged prior x.machine.external l.tid)
    (r0 : R x.machine) (room : suffix+1+armedCount x.machine.external ≤ budget) : TerminalGame l x budget := by
  induction budget generalizing x prior with
  | zero => omega
  | succ b ih =>
    obtain ⟨task,e,found,sys,num,args,_⟩ := pend.entry
    have nr : pipeNumber e=SYS_writev := congrArg BitVec.toNat (num.trans req.number)
    have fd : (pipeArgs e).arg1=2 := (congrArg RawArguments.arg1 args).trans req.descriptor
    have vec := (congrArg RawArguments.arg2 args).trans req.iovec
    have arity := (congrArg RawArguments.arg3 args).trans req.length
    have pending : PendingPipe l x.machine e := ⟨pend.current,⟨task,found,sys⟩,.inr (.inr nr)⟩
    obtain ⟨buffers,_⟩ := env.pending source input times phase pend.current req
    have silent : PipeQuiet x.machine := by
      refine ⟨?_,kernel.noKvm⟩
      intro tid t hit
      cases ready.only tid t hit
      exact (ready.exit.quiet.task pend.current hit).toTaskQuiet
    obtain ⟨r,turn⟩ := PipeWrite.diagnosticTurn (p:=p) (n:=len) (trailing:=trailing)
      device pending pipes ready.safe silent buffers kernel nr fd vec arity vector short charge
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
    · rcases (PipeWrite.callback ag ready.only pend times phase req input source scratch env lowRet).2 answers with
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
        have tail := resume ret post path vr returned.frame (keep r0 (step_next ret.step).1)
        exact .inr (.inr ⟨_,ret.step,observed,Nat.le_of_eq equal,tail.weaken (by rw [equal];omega)⟩)
    · rcases ag.trigger_every f answers with rej | ⟨opened,st,dl,tm,found,target,armed,go,spent⟩
      · exact .inl rej
      · have before : prior.openFiles.openFiles.get? f=some opened := by
          obtain ⟨_,_,_,_,_,eq⟩ := phase
          rw [eq] at found; exact found
        exact .inr (.inr ⟨_,go,⟨by simp [Composition.callAt],by simp [Composition.decodeAt]⟩,by omega,
          ih (ag.expired ..) (messageExpiryReady ready dl tm found target) (BuildTokenizerSampler.pipeFrameAfterExpiry dl tm pipes found target)
            ⟨noKvm_expiredKernel kernel.noKvm f st dl tm, kernel.noHandler, kernel.space, kernel.process,
              kernel.allocatedFiles, kernel.allocatedMappings, kernel.filesApart⟩ charge (pend.expired ..) (times.appendExpiry tm before target armed)
            (phase.expired ..) (keep r0 (step_next go).1) (by omega)⟩)
    · exact .inl (step_reject.mpr (writerReject ready (d:=.reapExternal pid) rfl))
    · exact .inl (step_reject.mpr (writerReject ready (d:=.network id ev) rfl))
    · exact passive.elim

theorem diagnosticPendingGame {l : Launch} {writer : Call} {sp regs stack p len trailing suffix}
    (device : PipeDevice l) (input : Input writer 2) (source : Source writer sp)
    (scratch : Scratch writer) (env : PipeWrite.Environment writer 2 l.ports.sink)
    (lowRet : writer.ret.toNat < Memory.userLimit)
    (req : Request writer 2 (iovAddr writer) (iovCount writer) (buffered writer+count writer) regs)
    (vector : entries writer = ReadCheckpoint.diagnosticBuffers p len trailing) (short : len ≤ 22)
    (resume : ∀ {before y : LinuxUserProofs.VM.State image} {answers raw kernel w o},
      CallReturns instrs.lifting before answers l.tid "__stdio_write" 12 stack
        (Fn.__stdio_write.b12 place___stdio_write) kernel w y →
      PipeWrite.Post writer 2 l.ports.sink l.tid before.machine raw kernel y.machine.external w o →
      ExecWithin image 39 (WriteRequest.block 12 Fn.__stdio_write.b12 w y.machine.external []) o →
      TravelReady l y.machine → PipeFrame l y.machine → TerminalGame l y (suffix+armedCount y.machine.external))
    (budget : Nat) {x : LinuxUserProofs.VM.State image} {prior : KernelData}
    (ag : Agrees instrs.lifting x) (ready : TravelReady l x.machine) (pipes : PipeFrame l x.machine)
    (kernel : Concrete.KernelStore x.machine)
    (charge : (pipeBytes x.machine l.ports.sink).length + stdoutPending x.machine + len ≤ Llama2c.outMax)
    (pend : PendingCall x l.tid "__stdio_write" 11 12 stack regs)
    (times : TimersExpired (prepared writer) prior) (phase : PhaseChanged prior x.machine.external l.tid)
    (room : suffix+1+armedCount x.machine.external ≤ budget) : TerminalGame l x budget :=
  diagnosticPendingGameAlong (fun _ => True) (fun _ _ => trivial) device input source scratch env lowRet req
    vector short (fun ret post path ready pipes _ => resume ret post path ready pipes)
    budget ag ready pipes kernel charge pend times phase trivial room

set_option maxRecDepth 22000 in
set_option maxHeartbeats 1200000 in
theorem writerPC (v m rs) : OrdinaryPC (WriteRequest.block 11 Fn.__stdio_write.b11 v m rs) := by
  have placed : image.entry "__stdio_write"=some ⟨Fn.__stdio_write.fn,place___stdio_write⟩ :=
    Image.ofList_entry (code:=code) namesNodup (e:=⟨Fn.__stdio_write.fn,place___stdio_write⟩)
      (i:=Img.entries.findIdx (fun e => e.fn.name=="__stdio_write")) rfl
  refine ⟨0x40f0d3,?_,by decide,by decide,by shutdown_decoder,.inl (by decide)⟩
  change (image.entry "__stdio_write").map _ = _;rw [placed];rfl

theorem writerInstruction {v m rs args} (step : (WriteRequest.block 11 Fn.__stdio_write.b11 v m rs).blockStep image =
    .kernel args m (.block "__stdio_write" 11 12 rs)) (k : KernelData) :
    (WriteRequest.block 11 Fn.__stdio_write.b11 v k rs).step image = .kernel args k (.block "__stdio_write" 11 12 rs) := by
  apply KernelStep.instruction WriteRequest.syscallSite
  rw [Thread.blockStep_enter WriteRequest.lookup] at step ⊢
  change Thread.Outcome.kernel _ _ _ = Thread.Outcome.kernel _ _ _ at step
  rw [←(Thread.Outcome.kernel.inj step).1];rfl

end ProvableZdr.Llama2c.RunState.Machine
