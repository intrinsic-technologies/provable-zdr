import ProvableZdr.Llama2c.Musl.Stdio.PipeWrite.Fwrite

namespace ProvableZdr.Llama2c.Musl.Stdio.PipeWrite
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img WriteRequest Composition

/-- Instructions between the return of fwrite and the caller's call to exit. -/
def ExitEdge (c : Call) (stack : List (Frame KernelData)) (status : BitVec 64)
    (n : Nat) (store : KernelData) : Prop :=
  ∀ result, c.Returns result → result.store = store →
    ∃ u args m frames entry, Thread.ret image stack result = .next u ∧ word args 7 = status ∧
      Thread.enterFn image "exit" args m frames = some entry ∧ StepsLe image n u entry

/-- A native return and its continuation refer to the same physical syscall reply. -/
def ExitsAfter {K : Knows} (L : Lifting image K) (x : LinuxUserProofs.VM.State image)
    (tid : Tid) (writer : Call) (fd : BitVec 32) (id : PipeId) (stack : List (Frame KernelData))
    (status : BitVec 64) (n : Nat) (answers : List Syscalls.Answer) (y : LinuxUserProofs.VM.State image) : Prop :=
  ∃ raw kernel w o, CallReturns L x answers tid "__stdio_write" 12 (Fwrite.frames stack)
      (Fn.__stdio_write.b12 place___stdio_write) kernel w y ∧
    Post writer fd id tid x.machine raw kernel y.machine.external w o ∧
    ∃ args m frames entry, word args 7 = status ∧ Thread.enterFn image "exit" args m frames = some entry ∧
      StepsLe image (57+n) (block 12 Fn.__stdio_write.b12 w y.machine.external (Fwrite.frames stack)) entry

theorem writevThenExit {K : Knows} {L : Lifting image K} {x : LinuxUserProofs.VM.State image}
    {tid c core writer fd id sp v stack status n prior}
    (ag : Agrees L x) (only : OnlyTask x.machine tid)
    (pend : PendingCall x tid "__stdio_write" 11 12 (Fwrite.frames stack) v)
    (times : TimersExpired (prepared writer) prior) (phase : PhaseChanged prior x.machine.external tid)
    (req : Request writer fd (iovAddr writer) (iovCount writer) (buffered writer+count writer) v)
    (input : Input writer fd) (src : Source writer sp) (scratch : Scratch writer)
    (env : Environment writer fd id) (retLow : writer.ret.toNat < Memory.userLimit)
    (frame : FwriteFrame c core writer)
    (edge : ∀ raw kernel resumed w o, Post writer fd id tid x.machine raw kernel resumed w o →
      ExitEdge c stack status n o.store) :
    ReplyEvery K tid x ∧ ∀ answers, (linuxUserVM image K).step x (.reply answers) = .reject ∨
      ∃ y, ExitsAfter L x tid writer fd id stack status n answers y := by
  obtain ⟨productive, each⟩ := callback ag only pend times phase req input src scratch env retLow
  refine ⟨productive, fun answers => ?_⟩
  rcases each answers with reject | ⟨raw,kernel,w,y,o,returned,path,post⟩
  · exact .inl reject
  exact .inr ⟨y,raw,kernel,w,o,returned,post,
    fwriteThenExit frame scratch post path stack status n (edge _ _ _ _ _ post)⟩

/-- A charged stderr diagnostic combines the frozen device return and the native
    callback on the very same accepted answer and machine state. -/
theorem diagnosticThenExit {K : Knows} {L : Lifting image K} {x : LinuxUserProofs.VM.State image}
    {l c core writer sp v stack status n p len trailing prior}
    (ag : Agrees L x) (only : OnlyTask x.machine l.tid)
    (pend : PendingCall x l.tid "__stdio_write" 11 12 (Fwrite.frames stack) v)
    (times : TimersExpired (prepared writer) prior) (phase : PhaseChanged prior x.machine.external l.tid)
    (req : Request writer 2 (iovAddr writer) (iovCount writer) (buffered writer+count writer) v)
    (input : Input writer 2) (src : Source writer sp) (scratch : Scratch writer)
    (env : Environment writer 2 l.ports.sink) (retLow : writer.ret.toNat < Memory.userLimit)
    (frame : FwriteFrame c core writer)
    (device : PipeDevice l) (pipes : PipeFrame l x.machine)
    (safe : Spec.Llama2c.Safe l.initial x.machine l.tid l.ports) (quiet : PipeQuiet x.machine)
    (store : Concrete.KernelStore x.machine) (shape : entries writer = Llama2c.ReadCheckpoint.diagnosticBuffers p len trailing)
    (short : len ≤ 22)
    (reserve : (Spec.Llama2c.pipeBytes x.machine l.ports.sink).length + stdoutPending x.machine + len ≤ Spec.Llama2c.outMax)
    (edge : ∀ raw kernel resumed w o, Post writer 2 l.ports.sink l.tid x.machine raw kernel resumed w o →
      ExitEdge c stack status n o.store) :
    ReplyEvery K l.tid x ∧ ∃ e, PendingPipe l x.machine e ∧ ∃ r : PipeRequest l x.machine e,
      ∀ answers, (linuxUserVM image K).step x (.reply answers) = .reject ∨
        ∃ y, PipeReturned r answers y.machine ∧ ExitsAfter L x l.tid writer 2 l.ports.sink stack status n answers y := by
  obtain ⟨task,e,found,sys,nr,args,_⟩ := pend.entry
  have number : pipeNumber e = Spec.Llama2c.SYS_writev :=
    congrArg BitVec.toNat (nr.trans req.number)
  have arguments : pipeArgs e = callArguments v := args
  have fd : (pipeArgs e).arg1 = 2 := (congrArg (·.arg1) arguments).trans req.descriptor
  have pending : PendingPipe l x.machine e := ⟨pend.current,⟨task,found,sys⟩,.inr (.inr number)⟩
  obtain ⟨buffers, _⟩ := env.pending src input times phase pend.current req
  obtain ⟨r,turn⟩ := diagnosticTurn device pending pipes safe quiet buffers store number fd
    ((congrArg (·.arg2) arguments).trans req.iovec) ((congrArg (·.arg3) arguments).trans req.length) shape short reserve
  obtain ⟨enabled,each⟩ := writevThenExit ag only pend times phase req input src scratch env retLow frame edge
  refine ⟨enabled,e,pending,r,fun answers => ?_⟩
  rcases each answers with reject | ⟨y,raw,kernel,w,o,returned,post,exited⟩
  · exact .inl reject
  exact .inr ⟨y,(turn.accepted (step_next returned.step).1).2,raw,kernel,w,o,returned,post,exited⟩

end ProvableZdr.Llama2c.Musl.Stdio.PipeWrite
