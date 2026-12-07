import ProvableZdr.Llama2c.Musl.Stdio.PipeWrite.Callback
import ProvableZdr.Llama2c.Musl.Stdio.VfprintfTempFlush
import ProvableZdr.Llama2c.Musl.Stdio.VfprintfTempReturn

namespace ProvableZdr.Llama2c.Musl.Stdio.Vfprintf
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

/-- Both pipe answers resume the actual vfprintf frame, undo its temporary
    buffer and execute its RET on the original caller stack. -/
theorem pipeFlushReturn {c mid writer fd id tid before raw kernel resumed v o}
    (sub : FlushAt c mid writer) (push : Writable code mid.store (coreSlot c) 8)
    (post : PipeWrite.Post writer fd id tid before raw kernel resumed v o)
    (path : ExecWithin image 39 (WriteRequest.block 12 Fn.__stdio_write.b12 v resumed []) o)
    (file : FileAccess o.store (stream c)) (rd : Readable o.store (oldBuffer c) 8)
    (foot : OutputFooter c (unbuffer c o.store)) :
    ∃ result, c.Returns result ∧ result.store = restored c (unbuffer c o.store) ∧
      ∀ stack u, Thread.ret image stack result = .next u →
        StepsLe image 69 (WriteRequest.block 12 Fn.__stdio_write.b12 v resumed (writeFrames stack)) u := by
  obtain ⟨_,live,lock,_⟩ := sub.resume push post.returned.abi []
  obtain ⟨result,tailPath,abi,store,_⟩ := tempReturn live lock file rd foot
  refine ⟨result,abi,store,?_⟩
  intro stack u pop
  obtain ⟨i,z,hi,front,last⟩ := path.under rfl (writeFrames stack)
  obtain ⟨j,y,hj,tailSteps,ret⟩ := tailPath.under rfl stack
  have resume := (sub.resume push post.returned.abi stack).1
  exact ⟨i + ((j + 1) + 1), by omega, front.trans (.succ (last.trans resume)
    (tailSteps.trans (.succ (ret.trans pop) (.zero _))))⟩

open PipeWrite WriteRequest Composition

/-- Follow the accepted stderr reply through the writer, buffer restoration,
    vfprintf RET and the caller's exit(1) edge. -/
theorem pipeFlushThenExit {K : Knows} {L : Lifting image K} {x : LinuxUserProofs.VM.State image}
    {tid c mid writer id sp v stack prior n}
    (ag : Agrees L x) (only : OnlyTask x.machine tid)
    (pend : PendingCall x tid "__stdio_write" 11 12 (writeFrames stack) v)
    (times : TimersExpired (prepared writer) prior) (phase : PhaseChanged prior x.machine.external tid)
    (req : Request writer 2 (iovAddr writer) (iovCount writer) (buffered writer + count writer) v)
    (input : Input writer 2) (src : Source writer sp) (scratch : Scratch writer)
    (env : PipeWrite.Environment writer 2 id) (low : writer.ret.toNat < Memory.userLimit)
    (sub : FlushAt c mid writer) (push : Writable code mid.store (coreSlot c) 8)
    (room : ∀ raw k m w o, PipeWrite.Post writer 2 id tid x.machine raw k m w o →
      FileAccess o.store (stream c) ∧ Readable o.store (oldBuffer c) 8 ∧ OutputFooter c (unbuffer c o.store))
    (edge : ∀ raw k m w o, PipeWrite.Post writer 2 id tid x.machine raw k m w o →
      ∀ result, c.Returns result → result.store = restored c (unbuffer c o.store) →
      ∃ u args m frames entry, Thread.ret image stack result = .next u ∧ word args 7 = 1 ∧
        Thread.enterFn image "exit" args m frames = some entry ∧ StepsLe image n u entry) :
    ReplyEvery K tid x ∧ ∀ answers, (linuxUserVM image K).step x (.reply answers) = .reject ∨
      ∃ y k w args m frames entry, CallReturns L x answers tid "__stdio_write" 12 (writeFrames stack)
        (Fn.__stdio_write.b12 place___stdio_write) k w y ∧ word args 7 = 1 ∧
        Thread.enterFn image "exit" args m frames = some entry ∧ StepsLe image (69+n)
          (WriteRequest.block 12 Fn.__stdio_write.b12 w y.machine.external (writeFrames stack)) entry := by
  obtain ⟨enabled,each⟩ := PipeWrite.callback ag only pend times phase req input src scratch env low
  refine ⟨enabled, fun answers => ?_⟩
  rcases each answers with reject | ⟨raw,k,w,y,o,returned,path,post⟩
  · exact .inl reject
  obtain ⟨file,read,footer⟩ := room _ _ _ _ _ post
  obtain ⟨result,abi,stored,steps⟩ := pipeFlushReturn sub push post path file read footer
  obtain ⟨u,args,m,frames,entry,pop,status,entered,exits⟩ := edge _ _ _ _ _ post result abi stored
  exact .inr ⟨y,k,w,args,m,frames,entry,returned,status,entered,(steps stack u pop).trans exits⟩

end ProvableZdr.Llama2c.Musl.Stdio.Vfprintf
