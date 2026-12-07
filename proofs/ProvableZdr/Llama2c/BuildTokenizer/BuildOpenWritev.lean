import ProvableZdr.Llama2c.Musl.Fmt.Print.FittingSteps
import ProvableZdr.Llama2c.BuildTokenizer.BuildOpenEmit
import ProvableZdr.Llama2c.BuildTokenizer.BuildOpenWriteBytes
import ProvableZdr.Llama2c.Musl.Fmt.Print.PureEmit

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Musl.Fmt Musl.Fmt.Print Musl.Fmt.Scan
set_option maxRecDepth 6000

def openEmitCostFor {sink writer} (a : EmitContext sink writer) :=
  replayCost (24+itemCost a.items) (57+(10*a.writes.limit+73)) (a.items.flatMap Item.chunks).length

abbrev openEmitCost {sink} (a : EmitContext sink fittingWriterSpec) := openEmitCostFor a

/-- At entry to writev the flush receives the live temporary buffer on fd 2.
    Its caller supplies zero bytes and the iovec array is in the reached store. -/
def OpenWritevFor (inner : Call) (t : Thread KernelData) (s : Frames) (data : List UInt8) : Prop :=
  ∃ regs w, t=WriteRequest.block 11 Img.Fn.__stdio_write.b11 w (WriteRequest.prepared inner) (Vfprintf.writeFrames s) ∧
    t.blockStep Img.image=.kernel regs (WriteRequest.prepared inner) (.block "__stdio_write" 11 12 (Vfprintf.writeFrames s)) ∧
    WriteRequest.Request inner 2 (WriteRequest.iovAddr inner) (WriteRequest.iovCount inner) (WriteRequest.buffered inner) regs ∧
    Musl.IovecsAt (WriteRequest.prepared inner) (WriteRequest.iovAddr inner) (WriteRequest.entries inner) ∧
    WriteRequest.bytes inner=0 ∧ WriteRequest.count inner=0 ∧ (WriteRequest.buffered inner).toNat=data.length ∧
    (WriteRequest.entries inner).flatMap (WriteRequest.chunk (WriteRequest.prepared inner))=data

def OpenWritevAt (t : Thread KernelData) (s : Frames) (data : List UInt8) : Prop :=
  ∃ inner, OpenWritevFor inner t s data

/-- Run the actual tokenizer format using the fitting, syscall-free __fwritex
    contract and return through vfprintf to its first writev. The emitter's
    entry and its physical flush postcondition refer to the same activation. -/
theorem openEmitWritevFor {requireQuiet : Bool} {sink} {a : EmitContext sink (fittingWriter requireQuiet)} {vf checked t}
    (upper : (Vfprintf.coreSlot vf).toNat+200≤Memory.userLimit) (ready : EmitEntry .tokenizer a) (values : a.values=[.str (Musl.Stdio.Formats.ascii "/t")])
    (child : Vfprintf.CoreChild vf a.caller (Vfprintf.stream vf)) (bp : word a.caller.args 5=0)
    (mem : a.caller.mem=Vfprintf.freshMem .temporary vf checked)
    (room : Vfprintf.FreshRoom .temporary vf checked) (flush : ∀ k, a.result k → OpenFlush vf k) (s : Frames)
    (hit : Thread.enterFn Img.image "printf_core" a.caller.args a.caller.mem (Vfprintf.frame 8 Vfprintf.OutputSite.temporary.pc::s)=some t) :
    ∃ mid u inner, Vfprintf.FlushAt vf mid inner ∧ a.caller.Returns mid ∧ word mid.values 0=17 ∧ a.result mid.store ∧
      (clearFile a.file mid.store → sink.Emits a.file (Musl.Stdio.Formats.ascii "couldn't load /t\n") a.caller.mem mid.store) ∧
      (pending mid.store (Vfprintf.stream vf)≠0 → OpenWritevFor inner u s (openPending (Vfprintf.stream vf) mid.store)) ∧
      StepsLe Img.image (openEmitCostFor a+38) t u := by
  obtain ⟨mid,run,done_,result,effect⟩ := emitWithin alignedRead ready (fittingWithinLimit requireQuiet a.writes.limit)
  let stack := Vfprintf.frame 8 Vfprintf.OutputSite.temporary.pc::s
  obtain ⟨n,y,bound,body,ret⟩ := run.under rfl stack
  have entry : (Musl.Fmt.Print.block 0 Img.Fn.printf_core.b0 a.caller.args a.caller.mem).withStack stack=t := by
    rw [Thread.enterFn_of_func lookupCore,Thread.enter_of_func lookupCore] at hit
    exact Option.some.inj hit
  rw [entry] at body
  have back := Vfprintf.outputResume .temporary child mem room.link done_.1 s
  have finish : StepsLe Img.image (openEmitCostFor a+1) t (Vfprintf.block 8 Img.Fn.vfprintf.b8 mid.values mid.store s) :=
    ⟨n+1,Nat.succ_le_succ bound,body.trans (.succ (ret.trans back) (.zero _))⟩
  obtain ⟨inner,w,regs,call,last,sys,req,iovs,bytes,count,_⟩ := (flush _ result).writev child bp done_.1 s
  have rv := done_.2.1
  have length : (a.bytes .tokenizer).length=17 := by unfold EmitContext.bytes; rw [values]; decide +kernel
  rw [length] at rv
  have rendered : Musl.Fmt.renderTemplate .tokenizer a.values=Musl.Stdio.Formats.ascii "couldn't load /t\n" := by rw [values]; decide +kernel
  refine ⟨mid,_,inner,call,done_.1,rv,result,fun good => rendered ▸ (effect good).1.2.1,?_,finish.trans last⟩
  intro nz
  obtain ⟨size,payload⟩ := (flush _ result).payload call upper nz
  exact ⟨regs,w,rfl,sys,req,iovs,bytes,count,size.trans List.length_ofFn.symm,payload⟩

theorem openEmitWritev {sink} {a : EmitContext sink fittingWriterSpec} {vf checked t}
    (upper : (Vfprintf.coreSlot vf).toNat+200≤Memory.userLimit) (ready : EmitEntry .tokenizer a) (values : a.values=[.str (Musl.Stdio.Formats.ascii "/t")])
    (child : Vfprintf.CoreChild vf a.caller (Vfprintf.stream vf)) (bp : word a.caller.args 5=0)
    (mem : a.caller.mem=Vfprintf.freshMem .temporary vf checked)
    (room : Vfprintf.FreshRoom .temporary vf checked) (flush : ∀ k, a.result k → OpenFlush vf k) (s : Frames)
    (hit : Thread.enterFn Img.image "printf_core" a.caller.args a.caller.mem (Vfprintf.frame 8 Vfprintf.OutputSite.temporary.pc::s)=some t) :
    ∃ mid u, a.caller.Returns mid ∧ word mid.values 0=17 ∧ a.result mid.store ∧
      (clearFile a.file mid.store → sink.Emits a.file (Musl.Stdio.Formats.ascii "couldn't load /t\n") a.caller.mem mid.store) ∧
      (pending mid.store (Vfprintf.stream vf)≠0 → OpenWritevAt u s (openPending (Vfprintf.stream vf) mid.store)) ∧
      StepsLe Img.image (openEmitCost a+38) t u := by
  obtain ⟨mid,u,inner,_,abi,count,result,emitted,packet,path⟩ :=
    openEmitWritevFor (requireQuiet:=true) upper ready values child bp mem room flush s hit
  exact ⟨mid,u,abi,count,result,emitted,fun dirty => ⟨inner,packet dirty⟩,path⟩

end ProvableZdr.Llama2c.BuildTokenizer.Build
