import ProvableZdr.Llama2c.RunState.Machine.MessagePending
import ProvableZdr.Llama2c.RunState.Machine.GuardMessage

namespace ProvableZdr.Llama2c.RunState.Machine
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Spec Spec.Llama2c Composition Composition.Concrete Composition.CallLegs Llama2c.Main Llama2c.Main.Exit Musl.Stdio WriteRequest Llama2c.Calls

set_option maxRecDepth 22000 in
set_option maxHeartbeats 1200000 in
private theorem writerPC (v m rs) : OrdinaryPC (WriteRequest.block 11 Fn.__stdio_write.b11 v m rs) := by
  have placed : image.entry "__stdio_write"=some ⟨Fn.__stdio_write.fn,place___stdio_write⟩ :=
    Image.ofList_entry (code:=code) namesNodup (e:=⟨Fn.__stdio_write.fn,place___stdio_write⟩)
      (i:=Img.entries.findIdx (fun e => e.fn.name=="__stdio_write")) rfl
  refine ⟨0x40f0d3,?_,by decide,by decide,by shutdown_decoder,.inl (by decide)⟩
  change (image.entry "__stdio_write").map _ = _;rw [placed];rfl

private theorem writerInstruction {v m rs args} (step : (WriteRequest.block 11 Fn.__stdio_write.b11 v m rs).blockStep image =
    .kernel args m (.block "__stdio_write" 11 12 rs)) (k : KernelData) :
    (WriteRequest.block 11 Fn.__stdio_write.b11 v k rs).step image = .kernel args k (.block "__stdio_write" 11 12 rs) := by
  apply KernelStep.instruction WriteRequest.syscallSite
  rw [Thread.blockStep_enter WriteRequest.lookup] at step ⊢
  change Thread.Outcome.kernel _ _ _ = Thread.Outcome.kernel _ _ _ at step
  rw [←(Thread.Outcome.kernel.inj step).1];rfl

/-- The failed guard's actual physical prefix admits the message, observes
    its stderr reply, and terminates on the status-1 exit path. -/
theorem messageSuffix {l : Launch} (device : PipeDevice l) :
    MessageSuffix l (331+2*armedCount l.initial.external) := by
  intro row H session v m J g w args t now x cut entry site seen _ _ sp df controls msg fp en _ pref ag only actual times run
  have external_ : actual=x.machine.external := (runningAt ag run).1
  subst actual
  rw [Thread.enterFn_store en] at times
  let c : Call := ⟨args,x.machine.external⟩
  have input : MessageInput l (atPrefix l row) J c := (messageInput cut entry site seen sp df controls msg).afterTimers times
  have facts := messageKernel cut entry site seen sp df controls msg times
  have ready := (MessageProcess.ofKernel facts run.current).travel pref.memory.safe only
  have stack := messageCallerStack cut entry site sp msg
  have window : Window c.mem (c.rsp+8) 2216 1136 := stack.1.of_space (congrArg (·.getD {}) times.memory.1)
  have file : Fwrite.fp c=stderr := fp
  have src : Fwrite.src c=0x413000 := msg.text
  have len : Fwrite.total c=15 := by change word args 6*word args 2=15;rw [msg.width,msg.count];rfl
  have actualEnter : Thread.enterFn image "fwrite" args c.mem messageFwriteFrames=some (t.withStore c.mem) := by
    obtain ⟨F,body,fn,b,rfl⟩ := Thread.enterFn_eq_some en
    rw [Thread.enterFn_of_func fn];exact Thread.enter_of_blocks fn b _ _ _
  obtain ⟨t',core,writer,vv,regs,entered,reached,pieces,sys,request⟩ :=
    messagePrefixPieces input.stack input.floor input.files.staticErr file src len messageFwriteFrames
  cases Option.some.inj (entered.symm.trans actualEnter)
  have span := messageEntrySpan (c:=c) actualEnter pieces
  obtain ⟨restore,⟨space,source⟩,scratch,env,quiet⟩ := messageWriterAdmission input reached file src len
  have funds : MessageFunds l x.machine := by
    refine ⟨facts.toKernelStore,?_⟩
    have h := input.pristine.output
    change (pipeBytes x.machine l.ports.sink).length+stdoutPending x.machine+stderrPending x.machine=0 at h
    omega
  have game := messageSpanGame (suffix:=224) span (MessageFunds l) MessageFunds.native (fun tm => MessageFunds.expired tm)
    (fun ay running vr pp available elapsed => by
      apply messageCallGame (u:=WriteRequest.block 11 Fn.__stdio_write.b11 vv (prepared writer) (Fwrite.frames messageFwriteFrames))
        (suffix:=223) WriteRequest.syscallSite (writerInstruction sys) (fun k => writerPC vv k _)
        (MessageFunds l) (fun tm => MessageFunds.expired tm) _ _ ay running vr pp available elapsed (Nat.le_refl _)
      intro z captured prior az current pipes original before changed pending number live
      have atCall := original.phase changed (changed.current.symm.trans pending.current)
      exact messageWritePending input reached file src len device restore source scratch env quiet window stack.2
        (request.capture number live) _ az current pipes atCall pending before changed (Nat.le_refl _))
    ag run ready pref.memory.pipe funds
  exact terminalRowSuffix (universalTerminal l) game.held game.path pref.state (by have := pref.armed;omega)

end ProvableZdr.Llama2c.RunState.Machine
