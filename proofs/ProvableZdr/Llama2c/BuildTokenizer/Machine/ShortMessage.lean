import ProvableZdr.Llama2c.BuildTokenizer.BuildErrors
import ProvableZdr.Llama2c.Musl.Stdio.PipeWrite.DirectReturn
import ProvableZdr.Llama2c.Musl.Stdio.PipeWrite.Buffers

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Img PipeWrite WriteRequest Llama2c.Calls

set_option maxRecDepth 8192 in
/-- From build_tokenizer's short-read block through fwrite and __fwritex to
    the physical writev with one iovec for the twelve bytes at 0x41306a. -/
theorem shortMessagePrefix (v : Regs) (m : KernelData) (outer : Build.Frames) {above : Nat}
    (window : Window m (word v 4) 2216 above) (floor : 0x419000≤(word v 4).toNat-2216)
    (rep : FileRep m stderr .stderr) (read : Readable m 0x416fc0 8) (global : memLoad m 0x416fc0 64=stderr) :
    ∃ (c core writer : Call) (w regs : Regs), c.mem=Build.pushed v m 0x404505 ∧ c.rsp=Build.slot v ∧ c.ret=0x404505 ∧
      RegistersKeptBut [1,2,4,6,7] v c.args ∧ Fwrite.fp c=stderr ∧ Fwrite.src c=0x41306a ∧
      Fwrite.width c=1 ∧ word c.args 2=12 ∧
      DirectWriterAt 0x41306a 12 c core writer ∧
      StepsLe image 112 (Build.block 22 Fn.build_tokenizer.b22 v m outer)
        (block 11 Fn.__stdio_write.b11 w (prepared writer) (Fwrite.frames (Build.frames 23 0x404505 outer))) ∧
      (block 11 Fn.__stdio_write.b11 w (prepared writer) (Fwrite.frames (Build.frames 23 0x404505 outer))).blockStep image =
        .kernel regs (prepared writer) (.block "__stdio_write" 11 12 (Fwrite.frames (Build.frames 23 0x404505 outer))) ∧
      Request writer 2 (iovAddr writer) (iovCount writer) (buffered writer+count writer) regs := by
  have push : Writable code m (Build.slot v) 8 := window.writeAt (k:=8) (by decide) (by decide)
  obtain ⟨args,call,literal,width,items,file,sp,kept⟩ := Build.shortMessage v m outer read push
  let c : Call := ⟨args,Build.pushed v m 0x404505⟩
  have slot : c.rsp=Build.slot v := sp
  have frame : KeptBytes m c.mem [(Build.slot v,8)] := KeptBytes.store ..
  have same : FileRep c.mem stderr .stderr := by
    apply ReadCheckpoint.diagnosticKeepFile rep (fileAccessOf rep window.injective) frame
    intro z member
    obtain rfl := List.mem_singleton.mp member
    apply window.apartOut (k:=8) (by decide) (by omega) rep.readable.1
    right
    change 0x417020+232≤(word v 4).toNat-8
    omega
  have win : Window c.mem c.rsp 2208 8 := slot ▸
    ((window.lower (d:=8) (by decide)).shrink (Nat.le_refl _) (by omega)).of_space frame.space
  have bottom : 0x419000≤c.rsp.toNat-2208 := by
    rw [slot,show (Build.slot v).toNat = (word v 4).toNat-8 from window.at_ (by decide : 8≤2216)]
    omega
  have hw : Fwrite.width c=1 := width
  have hn : word c.args 2=12 := items
  have total : Fwrite.total c=12 := by rw [Fwrite.total,hw,hn]; rfl
  have pc : c.ret=0x404505 := by
    unfold Call.ret; rw [slot]; exact memLoad_memStore_kernel code m _ (by decide) (by decide) _ push
  obtain ⟨t,core,writer,w,regs,en,site,walk,sys,request⟩ := stderrDirectPrefix win bottom same
    (file.trans global) literal total (by decide) (Build.frames 23 0x404505 outer)
  change Thread.enterFn image "fwrite" args (Build.pushed v m 0x404505) _ = some t at en
  rw [en] at call
  have prefix_ := StepsLe.blockAt Build.lookup call (by decide : max 1 (Fn.build_tokenizer.counts 22).length ≤ 5)
  exact ⟨c,core,writer,w,regs,rfl,slot,pc,kept,file.trans global,literal,hw,hn,site,prefix_.trans walk,sys,request⟩

/-- Every accepted stderr writev reply returns through both native epilogues
    to block 23, including the failed-write branch. -/
theorem shortMessageReply {K : Knows} {L : Lifting image K} {tid : Tid} {id : PipeId}
    {α : Type} {obs : KernelState → Decision → List α} {acc : List α}
    {c core writer : Call} {sp v regs} (outer : Build.Frames)
    (site : DirectWriterAt 0x41306a 12 c core writer) (pc : c.ret=0x404505)
    (frame : FwriteFrame c core writer) (src : Source writer sp) (scratch : Scratch writer)
    (env : PipeWrite.Environment writer 2 id)
    (quiet : ∀ s : KernelState, ReachableTimersQuiet {s with external := writer.mem} tid)
    (sys : (block 11 Fn.__stdio_write.b11 v (prepared writer) (Fwrite.frames (Build.frames 23 0x404505 outer))).blockStep image =
      .kernel regs (prepared writer) (.block "__stdio_write" 11 12 (Fwrite.frames (Build.frames 23 0x404505 outer))))
    (req : Request writer 2 (iovAddr writer) (iovCount writer) (buffered writer+count writer) regs) :
    CallsSegment L tid obs (fun log t => ∃ before answers out,
      log=acc++obs before (.reply answers) ∧ DirectReturned L 0x41306a 12 c writer tid id
        (Build.frames 23 0x404505 outer) before answers out ∧
      t=Build.block 23 Fn.build_tokenizer.b23 out.values out.store outer)
      59 acc (block 11 Fn.__stdio_write.b11 v (prepared writer) (Fwrite.frames (Build.frames 23 0x404505 outer))) := by
  apply directReplySegment (Build.frames 23 0x404505 outer) "build_tokenizer" 23
    (Fn.build_tokenizer.b23 place_build_tokenizer) outer site _ frame src scratch env quiet sys req
  intro out abi
  rw [Build.frames,Thread.ret_call,abi.1,pc,ite_eq_left (by decide),Thread.enter_of_func Build.lookup]
  rfl

/-- Physical resources used by the callback, including the actual pipe
    and the errno scratch that is used only on an error reply. -/
structure ShortWriteRoom (c core writer : Call) (tid : Tid) (id : PipeId) : Prop where
  saved : FwriteFrame c core writer
  source : ∃ sp, Source writer sp
  scratch : Scratch writer
  pipe : PipeWrite.Environment writer 2 id
  quiet : ∀ s : KernelState, ReachableTimersQuiet {s with external := writer.mem} tid

/-- The complete short-read message, from block 22 to block 23, keeps the
    pending machine and accepted answer for its single output syscall. -/
theorem shortMessageGameAt {K : Knows} {L : Lifting image K} {tid : Tid} {id : PipeId}
    {α : Type} {obs : KernelState → Decision → List α} {acc : List α}
    (v : Regs) (m : KernelData) (outer : Build.Frames) {above : Nat}
    (window : Window m (word v 4) 2216 above) (floor : 0x419000≤(word v 4).toNat-2216)
    (rep : FileRep m stderr .stderr) (read : Readable m 0x416fc0 8) (global : memLoad m 0x416fc0 64=stderr)
    (room : ∀ (c core writer : Call), c.mem=Build.pushed v m 0x404505 → c.rsp=Build.slot v → c.ret=0x404505 →
      RegistersKeptBut [1,2,4,6,7] v c.args → Fwrite.fp c=stderr → Fwrite.src c=0x41306a →
      Fwrite.width c=1 → word c.args 2=12 → DirectWriterAt 0x41306a 12 c core writer → ShortWriteRoom c core writer tid id) :
    CallsSegment L tid obs (fun log t => ∃ c core writer before answers out,
      c.mem=Build.pushed v m 0x404505 ∧ c.rsp=Build.slot v ∧ c.ret=0x404505 ∧ Fwrite.fp c=stderr ∧
      RegistersKeptBut [1,2,4,6,7] v c.args ∧ Fwrite.width c=1 ∧ word c.args 2=12 ∧
      DirectWriterAt 0x41306a 12 c core writer ∧ log=acc++obs before (.reply answers) ∧
      DirectReturned L 0x41306a 12 c writer tid id (Build.frames 23 0x404505 outer) before answers out ∧
      t=Build.block 23 Fn.build_tokenizer.b23 out.values out.store outer)
      171 acc (Build.block 22 Fn.build_tokenizer.b22 v m outer) := by
  obtain ⟨c,core,writer,w,regs,mem,sp,pc,kept,fp,lit,width,num,site,⟨n,bound,path⟩,sys,req⟩ :=
    shortMessagePrefix v m outer window floor rep read global
  have resource := room c core writer mem sp pc kept fp lit width num site
  obtain ⟨space,src⟩ := resource.source
  have game := shortMessageReply (L:=L) (obs:=obs) (acc:=acc) outer site pc resource.saved src resource.scratch
    resource.pipe resource.quiet sys req
  have leg := CallsInvariant.steps (fun loc => loc "build_tokenizer" _ 22 _ Build.lookup rfl) path game
  apply CallsSegment.mono (n:=n+59) _ (by omega)
  apply Calls.mapEnd leg
  rintro history y ⟨before,answers,out,observed,response,hit⟩
  exact ⟨c,core,writer,before,answers,out,mem,sp,pc,fp,kept,width,num,site,observed,response,hit⟩

theorem shortMessageGame {K : Knows} {L : Lifting image K} {tid : Tid} {id : PipeId}
    {α : Type} {obs : KernelState → Decision → List α} {acc : List α}
    (v : Regs) (m : KernelData) (outer : Build.Frames) {above : Nat}
    (window : Window m (word v 4) 2216 above) (floor : 0x419000≤(word v 4).toNat-2216)
    (rep : FileRep m stderr .stderr) (read : Readable m 0x416fc0 8) (global : memLoad m 0x416fc0 64=stderr)
    (room : ∀ (c core writer : Call), c.mem=Build.pushed v m 0x404505 → c.rsp=Build.slot v → c.ret=0x404505 →
      RegistersKeptBut [1,2,4,6,7] v c.args → Fwrite.fp c=stderr → Fwrite.src c=0x41306a →
      Fwrite.width c=1 → word c.args 2=12 → DirectWriterAt 0x41306a 12 c core writer → ShortWriteRoom c core writer tid id) :
    CallsSegment L tid obs (fun log t => ∃ c core writer before answers out,
      c.mem=Build.pushed v m 0x404505 ∧ c.rsp=Build.slot v ∧ c.ret=0x404505 ∧
      RegistersKeptBut [1,2,4,6,7] v c.args ∧ Fwrite.width c=1 ∧ word c.args 2=12 ∧
      DirectWriterAt 0x41306a 12 c core writer ∧ log=acc++obs before (.reply answers) ∧
      DirectReturned L 0x41306a 12 c writer tid id (Build.frames 23 0x404505 outer) before answers out ∧
      t=Build.block 23 Fn.build_tokenizer.b23 out.values out.store outer)
      171 acc (Build.block 22 Fn.build_tokenizer.b22 v m outer) := by
  apply Calls.mapEnd (shortMessageGameAt (L:=L) (obs:=obs) (acc:=acc) v m outer window floor rep read global room)
  rintro log t ⟨c,core,writer,before,answers,out,mem,rsp,pc,_,kept,width,num,site,observed,reply,end_⟩
  exact ⟨c,core,writer,before,answers,out,mem,rsp,pc,kept,width,num,site,observed,reply,end_⟩

open Composition in
/-- The device contract and the libc return refer to the same pending
    writev, the same answers, and the same kernel successor. -/
theorem shortMessagePipe {l : Launch} {K : Knows} {L : Lifting image K}
    {c writer outer before answers out}
    (h : DirectReturned L 0x41306a 12 c writer l.tid l.ports.sink (Build.frames 23 0x404505 outer) before answers out)
    (device : PipeDevice l) (pipes : PipeFrame l before)
    (safe : Spec.Llama2c.Safe l.initial before l.tid l.ports) (quiet : PipeQuiet before)
    (store : Concrete.KernelStore before)
    (reserve : (Spec.Llama2c.pipeBytes before l.ports.sink).length + stdoutPending before + 12 ≤ Spec.Llama2c.outMax) :
    ∃ e, PendingPipe l before e ∧ ∃ r : PipeRequest l before e, ∃ z : LinuxUserProofs.VM.State image,
      PipeReturned r answers z.machine ∧ ∃ (y : LinuxUserProofs.VM.State image) (k : KernelData) (w : Regs), y.machine=before ∧
        CallReturns L y answers l.tid "__stdio_write" 12 (Fwrite.frames (Build.frames 23 0x404505 outer))
          (Fn.__stdio_write.b12 place___stdio_write) k w z := by
  obtain ⟨y,z,raw,k,w,mid,rfl,ret,post,_,_⟩ := h.reply
  obtain ⟨e,task,found,phase,nr,fd,vec,cnt⟩ := h.packet
  obtain ⟨sp,buffers⟩ := h.buffers
  have pending : PendingPipe l y.machine e := ⟨post.current,⟨task,found,phase⟩,.inr (.inr nr)⟩
  obtain ⟨r,turn⟩ := diagnosticTurn (p:=0x41306a) (n:=12) (trailing:=false) device pending pipes safe quiet
    buffers store nr fd vec cnt h.vector (by decide) reserve
  exact ⟨e,pending,r,z,(turn.accepted (step_next ret.step).1).2,y,k,w,rfl,ret⟩

end ProvableZdr.Llama2c.BuildTokenizer.Machine
