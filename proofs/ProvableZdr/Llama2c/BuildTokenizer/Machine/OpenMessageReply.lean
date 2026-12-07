import ProvableZdr.Llama2c.BuildTokenizer.Machine.OpenMessagePacket
import ProvableZdr.Llama2c.BuildTokenizer.Machine.OpenMessageEdge
import ProvableZdr.Llama2c.Musl.Stdio.VfprintfPipeTimers
import ProvableZdr.Llama2c.Musl.Stdio.PipeWrite.Buffers

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Musl.Stdio Img WriteRequest PipeWrite Composition

/-- On each accepted reply to the formatted diagnostic, the device reply,
    libc return, and status-one exit call are on the same execution path. -/
theorem openMessageReply {K : Knows} {L : Lifting image K} {x : LinuxUserProofs.VM.State image}
    {l : Launch} {p vf : Call} {mid writer sp rawRegs captured prior t} (outer : Build.Frames)
    (entry : Print.Entry p) (past : Print.Arrived p true vf) (pc : p.ret=0x404525)
    (flush : Vfprintf.FlushAt vf mid writer) (room : Build.OpenFlush vf mid.store)
    (packet : Build.OpenWritevFor writer t (Print.frames true (Build.frames 25 0x404525 outer)) (Formats.ascii "couldn't load /t\n"))
    (atSys : t.blockStep image=.kernel rawRegs (prepared writer)
      (.block "__stdio_write" 11 12 (Vfprintf.writeFrames (Print.frames true (Build.frames 25 0x404525 outer)))))
    (call : CallAt L l.tid rawRegs (Fn.__stdio_write.ir place___stdio_write) "__stdio_write" 11 12
      (Vfprintf.writeFrames (Print.frames true (Build.frames 25 0x404525 outer)))
      (TimersExpired (prepared writer)) x captured prior)
    (src : Source writer sp) (scratch : Scratch writer) (env : PipeWrite.Environment writer 2 l.ports.sink)
    (device : PipeDevice l) (pipes : PipeFrame l x.machine) (safe : Spec.Llama2c.Safe l.initial x.machine l.tid l.ports)
    (quiet : PipeQuiet x.machine) (store : Concrete.KernelStore x.machine)
    (reserve : (Spec.Llama2c.pipeBytes x.machine l.ports.sink).length+stdoutPending x.machine+17≤Spec.Llama2c.outMax)
    (initial : KernelState) (memory : initial.external=writer.mem) (timers : ReachableTimersQuiet initial l.tid)
    (footer : ∀ raw k m w o, PipeWrite.Post writer 2 l.ports.sink l.tid x.machine raw k m w o →
      FileAccess o.store (Vfprintf.stream vf) ∧ Readable o.store (Vfprintf.oldBuffer vf) 8 ∧
      Vfprintf.OutputFooter vf (Vfprintf.unbuffer vf o.store))
    (saved : ∀ raw k m w o, PipeWrite.Post writer 2 l.ports.sink l.tid x.machine raw k m w o →
      let retMem := Vfprintf.restored vf (Vfprintf.unbuffer vf o.store)
      Readable retMem p.rsp 8 ∧ memLoad retMem p.rsp 64=p.ret ∧ Writable code retMem p.rsp 8) :
    ReplyEvery K l.tid x ∧ ∃ e, PendingPipe l x.machine e ∧ ∃ request : PipeRequest l x.machine e,
      ∀ answers, (linuxUserVM image K).step x (.reply answers)=.reject ∨
      ∃ y k w result out args target, PipeReturned request answers y.machine ∧
        CallReturns L x answers l.tid "__stdio_write" 12 (Vfprintf.writeFrames (Print.frames true (Build.frames 25 0x404525 outer)))
          (Fn.__stdio_write.b12 place___stdio_write) k w y ∧
        (∃ raw written, PipeWrite.Post writer 2 l.ports.sink l.tid x.machine raw k y.machine.external w written ∧
          result.store=Vfprintf.restored vf (Vfprintf.unbuffer vf written.store)) ∧
        Vfprintf.PipeTempPost initial l.tid vf writer result ∧ p.Returns out ∧ out.store=result.store ∧
        word out.values 0=word result.values 0 ∧
        word args 7=1 ∧ word args 4=p.rsp ∧ RegistersKeptBut [4,7] out.values args ∧
        Thread.enterFn image "exit" args (Build.pushed out.values out.store Build.Failure.openFile.guard)
          (Build.frames 26 Build.Failure.openFile.guard outer)=some target ∧
        StepsLe image 74 (block 12 Fn.__stdio_write.b12 w y.machine.external
          (Vfprintf.writeFrames (Print.frames true (Build.frames 25 0x404525 outer)))) target := by
  obtain ⟨input,low,shape,regs,_,_,packetSys,issued,_⟩ := openMessagePacket room flush packet
  have same : regs=rawRegs := (Thread.Outcome.kernel.inj (packetSys.symm.trans atSys)).1
  subst regs
  have req := issued.capture call.number call.live
  obtain ⟨task,e,found,sys,nr,args,_⟩ := call.pending.entry
  have number : pipeNumber e=Spec.Llama2c.SYS_writev := congrArg BitVec.toNat (nr.trans req.number)
  have arguments : pipeArgs e=callArguments captured := args
  have pending : PendingPipe l x.machine e := ⟨call.pending.current,⟨task,found,sys⟩,.inr (.inr number)⟩
  obtain ⟨buffers,_⟩ := env.pending src input call.ready call.phase call.pending.current req
  obtain ⟨r,turn⟩ := diagnosticTurn device pending pipes safe quiet buffers store number
    ((congrArg (·.arg1) arguments).trans req.descriptor) ((congrArg (·.arg2) arguments).trans req.iovec)
    ((congrArg (·.arg3) arguments).trans req.length) shape (by decide) reserve
  obtain ⟨enabled,each⟩ := PipeWrite.callback call.agrees call.alone call.pending call.ready call.phase req input src scratch env low
  refine ⟨enabled,e,pending,r,fun answers => ?_⟩
  rcases each answers with reject | ⟨raw,k,w,y,o,returned,path,post⟩
  · exact .inl reject
  obtain ⟨file,read,foot⟩ := footer _ _ _ _ _ post
  obtain ⟨result,abi,restored,steps⟩ := Vfprintf.pipeFlushReturn flush room.call.push post path file read foot
  obtain ⟨rd,wordAt,wr⟩ := saved _ _ _ _ _ post
  obtain ⟨u,out,args,target,pop,ret,mem,value,status,rsp,kept,entered,edge⟩ :=
    openMessageExitEdge outer entry past pc abi (restored ▸ rd) (restored ▸ wordAt) (restored ▸ wr)
  exact .inr ⟨y,k,w,result,out,args,target,(turn.accepted (step_next returned.step).1).2,returned,⟨raw,o,post,restored⟩,
    Vfprintf.pipeTempPost memory timers post abi restored,ret,mem,value,status,rsp,kept,entered,(steps _ u pop).trans edge⟩

end ProvableZdr.Llama2c.BuildTokenizer.Machine
