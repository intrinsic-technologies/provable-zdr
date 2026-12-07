import ProvableZdr.Llama2c.ChatLoop.Output.PutcharWriter
import ProvableZdr.Llama2c.ChatLoop.Output.Direction

namespace ProvableZdr.Llama2c.ChatLoop.Output.RegularPutchar
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Musl.Stdio Overflow PipeWrite StackWords Img

structure OverflowRoom (a : FileCall) (c : Call) : Prop where
  entry : Overflow.Entry c
  allowed : Towrite.denied (memLoad c.mem (fp c) 32)=false
  send : Overflow.flush c
  target : field (setup c) (fp c) 72 64=link "__stdio_write"
  callback : ∀ v inner, Live c v → WriterChild c v (setup c) inner → WriterEntry (a.inner inner)
  saved : ∀ v inner, Live c v → WriterChild c v (setup c) inner →
    ∀ i : Overflow.Slot, i.val≤1 → ∀ w ∈ WriteRequest.footprint inner, Apart inner.mem (slot c i) 8 w.1 w.2
  byte : ∀ v inner, Live c v → WriterChild c v (setup c) inner →
    ∀ w ∈ WriteRequest.footprint inner, Apart inner.mem (byteSlot c) 1 w.1 w.2

structure Room (a : FileCall) : Prop extends Putchar.SlowRoom a.caller where
  timers : VisitTimers a.epoch a.caller.mem
  overflow : ∀ c, Putchar.Tail a.caller c → OverflowRoom a c

/-- A slow putchar tail-calls __overflow, executes its one-byte pipe write and
    returns the saved byte or EOF to the original caller. -/
def spec : CallsSpec true where
  Ctx := FileCall
  pre a v m := a.caller.Holds v m ∧ Room a
  post a o rs := a.caller.Returns o ∧ o.values[22]=a.caller.args[22] ∧
    ∃ c v inner mid before answers raw kernel, Putchar.Tail a.caller c ∧ Live c v ∧
      WriterChild c v (setup c) inner ∧ pipeWriteSpec.post (a.inner inner) mid rs ∧
      rs=[(before,.reply answers)] ∧ WriteAnswer before answers raw kernel ∧
      word o.values 0=(if word mid.values 0=1 then Putchar.value a.caller else 0xffffffff) ∧
      TimersExpired mid.store o.store ∧ VisitTimers kernel o.store

theorem budget (limit : Nat) : CallsBudgetAt image "putchar" spec limit 133 := by
  rintro a _ _ _ ⟨⟨rfl,rfl⟩,h⟩ stack
  obtain ⟨t,c,v,inner,start,outer,live,child,call⟩ := putcharToWriter false stack h.toSlowRoom (by
    intro c tail
    have room := h.overflow c tail
    exact ⟨room.entry,room.allowed,room.send,room.target⟩)
  have room := h.overflow c outer
  have ready := room.callback v inner live child
  obtain ⟨u,entered,run⟩ := pipeWriteBudget 0 (a.inner inner) inner.args inner.mem (Nat.le_refl 0)
    ⟨⟨rfl,rfl⟩,ready⟩ (writeFrames stack)
  have route := call u entered
  have entryDF := Direction.toChild start entered route
  obtain ⟨j,cap,path⟩ := route
  obtain ⟨_,eq⟩ := ((setupFrame c).trans (KeptBytes.store (setup c) (childSlot c) writePC)).eq
  have mem := child.memory.trans eq
  refine ⟨t,start,?_⟩
  intro K L tid cur only α obs acc
  have ovTask : CallsTaskEntry c.mem tid := outer.memory ▸ (show CallsTaskEntry a.caller.mem tid from ⟨cur,only⟩)
  have task : CallsTaskEntry inner.mem tid := ovTask.of_tasks (by rw [mem]) (by rw [mem])
  have tail_ : CallsSegment L tid obs (CallsEnd (K:=K) image spec a stack tid obs acc) (71+(7+1)) acc u := by
    apply Calls.resumeOrStop (b:=7) (run K L tid task.current task.alone α obs acc)
      (enterFn_store (Thread.Outcome.ofOption_eq_next.mpr entered) ▸ task)
    · intro mid rs post _
      obtain ⟨before,answers,raw,kernel,log,answer,boundary⟩ := writerBoundaryAtReturn post ready.scratch
      obtain ⟨back,native,ep,abi,value,store,timers⟩ := putcharAfterWriter stack outer room.entry live child
        (outer.memory ▸ h.timers) boundary (room.saved v inner live child) (room.byte v inner live child)
      have outDF := Compute.Forward.Run.returnedDF ProvableZdr.Llama2c.Basic.Direction.frozen Overflow.lookup
        (b:=9) (body:=Fn.__overflow.b9 place___overflow) rfl ep
      have midDF : mid.values[22]=inner.args[22] := by
        obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,df⟩ := post; exact df
      refine ⟨_,back,?_⟩
      apply CallReturn.segmentReturning ep rfl stack (fun loc => loc "__overflow" _ 9 _ Overflow.lookup rfl)
      intro w k elapsed ret
      exact CallsEnd.of_returnThread ret ⟨abi,outDF.trans (midDF.trans entryDF),c,v,inner,mid,before,answers,raw,
        kernel,outer,live,child,post,log,answer,value,store ▸ elapsed,timers.afterExpiry elapsed⟩ rfl
    · intro _ _ _ impossible; exact impossible.elim
    · intro _ _ _ impossible; exact impossible.elim
  exact (CallsInvariant.steps (fun loc => loc.enterFn start) path tail_).mono (by omega)

end ProvableZdr.Llama2c.ChatLoop.Output.RegularPutchar
