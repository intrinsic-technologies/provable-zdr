import ProvableZdr.Llama2c.BuildTokenizer.Machine.ShortRoom
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.MainLocals
import ProvableZdr.Llama2c.Musl.Stdio.Formats
import ProvableZdr.Mallocng.Launch

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86 X86Proofs X86Proofs.CFG LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Img PipeWrite
open WriteRequest Llama2c.Calls Composition Llama2c.Main.BuildTokenizerSampler

private theorem expiredPipes {a b : KernelData} (h : TimersExpired a b) : b.pipes=a.pipes := by
  induction h with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

set_option maxRecDepth 8192 in
/-- The caller's empty sink and stdout account still have room for the twelve
    bytes at the pending writev, including after side-event timer expiries. -/
theorem shortMessageReserve {l : Launch} {s before : KernelState} {v : Regs} {above}
    (win : Window s.external (word v 4) 2216 above) (bottom : 0x419000≤(word v 4).toNat-2216)
    (pristine : Pristine l s) {c core writer : Call} (mem : c.mem=Build.pushed v s.external 0x404505)
    (rsp : c.rsp=Build.slot v) (fp : Fwrite.fp c=stderr) (site : DirectWriterAt 0x41306a 12 c core writer)
    (current : before.external.current=some l.tid) {prior} (times : TimersExpired (prepared writer) prior)
    (phase : PhaseChanged prior before.external l.tid) :
    (Spec.Llama2c.pipeBytes before l.ports.sink).length+stdoutPending before+12≤Spec.Llama2c.outMax := by
  have push : KeptBytes s.external c.mem [(Build.slot v,8)] := mem ▸ KeptBytes.store ..
  have edits := (push.trans site.kept).trans (frame writer)
  have outer : Window c.mem c.rsp 2208 8 := rsp ▸
    ((win.lower (d:=8) (by decide)).shrink (Nat.le_refl _) (by omega)).of_space push.space
  have outerSp : c.rsp.toNat=(word v 4).toNat-8 := rsp ▸ win.at_ (by decide : 8≤2216)
  have floor : 0x419000≤c.rsp.toNat-2208 := by rw [outerSp]; omega
  have sp : writer.rsp=c.rsp-64 := site.inner.stack.trans site.outer.sp
  have addr : writer.rsp.toNat=c.rsp.toNat-64 := sp ▸ outer.at_ (by decide : 64≤2208)
  have w : Window writer.mem writer.rsp 992 8 := sp ▸
    ((outer.lower (d:=64) (by decide)).shrink (by decide) (by decide)).of_space site.kept.space
  have low : 0x419000≤writer.rsp.toNat-992 := by rw [addr]; omega
  have phys := phase.memory (phase.current.symm.trans current)
  have pipeEq : before.external.pipes=s.external.pipes := by
    obtain ⟨b,eqn⟩ := edits.eq
    exact (congrArg KernelData.pipes phase.eq_tasks).trans ((expiredPipes times).trans (eqn ▸ rfl))
  have sink : Spec.Llama2c.pipeBytes before l.ports.sink=Spec.Llama2c.pipeBytes s l.ports.sink := by
    simp only [Spec.Llama2c.pipeBytes,KernelData.pipe?,pipeEq]
  have load (a : Ptr) (base : stderr.toNat+Musl.Stdio.fileBytes≤a.toNat) (bound : a.toNat+8≤0x419000) :
      memLoad before.external a 64=memLoad s.external a 64 := by
    rw [Musl.memLoad_of_memory (phys.1.trans times.memory.1) (phys.2.trans times.memory.2.1)]
    rw [w.loadOut (frame writer) (slotsIn writer rfl (by decide) (by decide) _)
      ⟨Nat.le_trans bound (by decide),.inl (Nat.le_trans bound low)⟩]
    rw [site.loadOffFile outer (by decide) fp (.inr base) (Nat.le_trans bound floor)]
    apply win.loadOut push _ ⟨Nat.le_trans bound (by decide),.inl (Nat.le_trans bound bottom)⟩
    intro r hr
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨8,by decide,by change 8≤8+above; omega,rfl⟩
  have stdout_ : stdoutPending before=stdoutPending s := by
    unfold stdoutPending filePending
    rw [load (0x417220+40) (by decide) (by decide),load (0x417220+56) (by decide) (by decide)]
  rw [sink,stdout_]
  have zero := pristine.output
  have fits : 12≤Spec.Llama2c.outMax := by decide
  omega

set_option maxRecDepth 8192

private theorem messageByte : ∀ i : Fin (Formats.ascii "failed read\n").length,
    Mallocng.romLoad (0x41306a+i.val) 8=(Formats.ascii "failed read\n")[i].toBitVec := by decide +kernel

/-- The bytes the kernel copies from the one-element iovec are the twelve
    bytes of the linked literal, even after both libc functions save their frames. -/
theorem shortMessageBytes {m v above} (win : Window m (word v 4) 2216 above)
    (bottom : 0x419000≤(word v 4).toNat-2216) (ro : Mallocng.RodataAtLaunch m)
    {c core writer : Call} (mem : c.mem=Build.pushed v m 0x404505) (rsp : c.rsp=Build.slot v)
    (fp : Fwrite.fp c=stderr) (site : DirectWriterAt 0x41306a 12 c core writer) :
    outputBytes writer=Formats.ascii "failed read\n" := by
  have push : KeptBytes m c.mem [(Build.slot v,8)] := mem ▸ KeptBytes.store ..
  have outer : Window c.mem c.rsp 2208 8 := rsp ▸
    ((win.lower (d:=8) (by decide)).shrink (Nat.le_refl _) (by omega)).of_space push.space
  have addr : c.rsp.toNat=(word v 4).toNat-8 := rsp ▸ win.at_ (by decide : 8≤2216)
  have floor : 0x419000≤c.rsp.toNat-2208 := by rw [addr]; omega
  simp only [outputBytes,site.vector,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  have length : (Formats.ascii "failed read\n").length=12 := by decide +kernel
  apply List.ext_getElem
  · rw [length]; exact List.length_ofFn
  · intro i _ hi
    have bound : i<12 := length ▸ hi
    let a : Ptr := 0x41306a+BitVec.ofNat 64 i
    have pos : a.toNat=0x41306a+i := toNat_add_ofNat (n:=12) (by decide) bound
    have atSource : memLoad writer.mem a 8=memLoad c.mem a 8 := site.loadOffFile outer (by decide) fp
      (.inl (by rw [pos]; change 0x41306a+i+1≤0x417020; omega)) (by rw [pos]; change 0x41306a+i+1≤_; omega)
    have atCaller : memLoad c.mem a 8=memLoad m a 8 := by
      apply win.loadOut push _ ⟨by rw [pos]; change 0x41306a+i+1≤2^47; omega,
        .inl (by rw [pos]; change 0x41306a+i+1≤_; omega)⟩
      intro r hr; obtain rfl := List.mem_singleton.mp hr
      exact ⟨8,by decide,by change 8≤8+above; omega,rfl⟩
    have rom := ro.load a 8 (by rw [pos]; omega) (by rw [pos]; change 0x41306a+i+1≤0x415de8; omega)
    simp only [WriteRequest.chunk,List.getElem_ofFn]
    apply UInt8.toBitVec_inj.mp
    change memLoad writer.mem a 8=_
    rw [atSource,atCaller,rom,pos]
    exact messageByte ⟨i,hi⟩

/-- The complete native short-read diagnostic from block 22 through fwrite RET.
    Its observed writev carries the pipe reserve in the actual pending machine. -/
theorem shortMessageFromEntry {l : Launch} {s : KernelState} {K : Knows} {L : Lifting image K}
    {α : Type} {obs : KernelState → Decision → List α} {acc : List α}
    (v : Regs) (outer : Build.Frames) {above}
    (win : Window s.external (word v 4) 2216 above) (bottom : 0x419000≤(word v 4).toNat-2216)
    (user : (word v 4).toNat≤AddressSpace.userAddressLimit) (rep : FileRep s.external stderr .stderr)
    (read : Readable s.external 0x416fc0 8) (global : memLoad s.external 0x416fc0 64=stderr)
    (ro : Mallocng.RodataAtLaunch s.external) (fs : word v 53=0x418078)
    (fsRead : Readable s.external 0x418078 8) (self : memLoad s.external 0x418078 64=0x418078)
    (errnoWrite : Writable code s.external 0x4180ac 4)
    (store : Concrete.KernelStore s) (pipes : PipeFrame l s) (current : s.external.current=some l.tid)
    (pristine : Pristine l s) (quiet : PipeQuiet s) (timers : ReachableTimersQuiet s l.tid) :
    CallsSegment L l.tid obs (fun log t => ∃ c core writer before answers out,
      c.mem=Build.pushed v s.external 0x404505 ∧ c.rsp=Build.slot v ∧ c.ret=0x404505 ∧ Fwrite.fp c=stderr ∧
      RegistersKeptBut [1,2,4,6,7] v c.args ∧ Fwrite.width c=1 ∧ word c.args 2=12 ∧
      DirectWriterAt 0x41306a 12 c core writer ∧ log=acc++obs before (.reply answers) ∧
      DirectReturned L 0x41306a 12 c writer l.tid l.ports.sink (Build.frames 23 0x404505 outer) before answers out ∧ outputBytes writer=Formats.ascii "failed read\n" ∧
      (Spec.Llama2c.pipeBytes before l.ports.sink).length+stdoutPending before+12≤Spec.Llama2c.outMax ∧
      t=Build.block 23 Fn.build_tokenizer.b23 out.values out.store outer)
      171 acc (Build.block 22 Fn.build_tokenizer.b22 v s.external outer) := by
  have literal := ro.access 0x41306a 12 (by decide) (by decide)
  have fits : (Spec.Llama2c.pipeBytes s l.ports.sink).length+12≤Spec.Llama2c.outMax := by
    have zero := pristine.output; have small : 12≤Spec.Llama2c.outMax := by decide
    omega
  apply Calls.mapEnd (shortMessageGameAt (L:=L) (obs:=obs) (acc:=acc) v _ outer win bottom rep read global
    (fun _ _ _ mem rsp pc kept fp _ _ _ site => ShortWriteRoom.ofEntry win bottom user literal fs fsRead self
      errnoWrite store pipes current fits quiet timers mem rsp pc kept fp site))
  rintro log t ⟨c,core,writer,before,answers,out,mem,rsp,pc,fp,kept,width,num,site,observed,reply,end_⟩
  obtain ⟨_,_,_,_,_,_,rfl,_,post,_,_⟩ := reply.reply
  obtain ⟨prior,times,phase⟩ := post.entered
  exact ⟨c,core,writer,_,answers,out,mem,rsp,pc,fp,kept,width,num,site,observed,reply,shortMessageBytes win bottom ro mem rsp fp site,
    shortMessageReserve win bottom pristine mem rsp fp site post.current times phase,end_⟩

end ProvableZdr.Llama2c.BuildTokenizer.Machine
