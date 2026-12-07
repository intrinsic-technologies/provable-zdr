import ProvableZdr.Llama2c.ChatLoop.Output.PutcharWriter
import ProvableZdr.Llama2c.ChatLoop.Output.FirstBoundary

namespace ProvableZdr.Llama2c.ChatLoop.Output.FirstPutchar
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Musl.Stdio Overflow PipeWrite StackWords Img

structure OverflowRoom (a : FirstProbe.Context) (c : Call) : Prop where
  entry : Overflow.Entry c
  allowed : Towrite.denied (memLoad c.mem (fp c) 32)=false
  send : Overflow.flush c
  target : field (setup c) (fp c) 72 64=link "__stdout_write"
  callback : ∀ v inner, Live c v → WriterChild c v (setup c) inner → FirstProbe.Room (a.atCall inner)
  saved : ∀ v inner, Live c v → WriterChild c v (setup c) inner →
    ∀ probeBefore m deep, FirstProbe.Probed (a.atCall inner) probeBefore m →
    StdoutWrite.Child inner Syscalls.Errno.ENOTTY.result m deep →
    ∀ i : Overflow.Slot, i.val≤1 → ∀ w ∈ StdoutWrite.writes inner ++ WriteRequest.footprint deep, Apart inner.mem (slot c i) 8 w.1 w.2
  byte : ∀ v inner, Live c v → WriterChild c v (setup c) inner →
    ∀ probeBefore m deep, FirstProbe.Probed (a.atCall inner) probeBefore m →
    StdoutWrite.Child inner Syscalls.Errno.ENOTTY.result m deep →
    ∀ w ∈ StdoutWrite.writes inner ++ WriteRequest.footprint deep, Apart inner.mem (byteSlot c) 1 w.1 w.2

structure Room (a : FirstProbe.Context) : Prop extends Putchar.SlowRoom a.caller where
  timers : VisitTimers a.epoch a.caller.mem
  overflow : ∀ c, Putchar.Tail a.caller c → OverflowRoom a c

/-- On stdout’s first write, putchar runs the probe and the one-byte writev, then
    returns the saved byte or EOF to the original caller. -/
def spec : CallsSpec true where
  Ctx := FirstProbe.Context
  pre a v m := a.caller.Holds v m ∧ Room a
  post a o rs := a.caller.Returns o ∧ o.values[22]=a.caller.args[22] ∧
    ∃ c v inner mid before answers raw kernel, Putchar.Tail a.caller c ∧ Live c v ∧
      WriterChild c v (setup c) inner ∧ FirstProbe.spec.post (a.atCall inner) mid rs ∧
      (before,.reply answers) ∈ rs ∧ WriteAnswer before answers raw kernel ∧
      word o.values 0=(if word mid.values 0=1 then Putchar.value a.caller else 0xffffffff) ∧
      TimersExpired mid.store o.store ∧ VisitTimers kernel o.store

theorem budget (limit : Nat) : CallsBudgetAt image "putchar" spec limit 157 := by
  rintro a _ _ _ ⟨⟨rfl,rfl⟩,h⟩ stack
  obtain ⟨t,c,v,inner,start,outer,live,child,call⟩ := putcharToWriter true stack h.toSlowRoom (by
    intro c tail
    have room := h.overflow c tail
    exact ⟨room.entry,room.allowed,room.send,room.target⟩)
  have room := h.overflow c outer
  have ready := room.callback v inner live child
  obtain ⟨u,entered,run⟩ := FirstProbe.budget 0 (a.atCall inner) inner.args inner.mem (Nat.le_refl 0)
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
  have tail_ : CallsSegment L tid obs (CallsEnd (K:=K) image spec a stack tid obs acc) (95+(7+1)) acc u := by
    apply Calls.resumeOrStop (b:=7) (run K L tid task.current task.alone α obs acc)
      (enterFn_store (Thread.Outcome.ofOption_eq_next.mpr entered) ▸ task)
    · intro mid rs post _
      obtain ⟨probeBefore,m,deep,before,answers,raw,kernel,probed,_,sub,log,answer,boundary⟩ := FirstProbe.boundary ready post
      obtain ⟨back,native,ep,abi,value,store,timers⟩ := putcharAfterWriterFrame stack outer room.entry live child
        (outer.memory ▸ h.timers) boundary (room.saved v inner live child probeBefore m deep probed sub) (room.byte v inner live child probeBefore m deep probed sub)
      have outDF := Compute.Forward.Run.returnedDF ProvableZdr.Llama2c.Basic.Direction.frozen Overflow.lookup
        (b:=9) (body:=Fn.__overflow.b9 place___overflow) rfl ep
      have midDF : mid.values[22]=inner.args[22] := post.2.1
      refine ⟨_,back,?_⟩
      apply CallReturn.segmentReturning ep rfl stack (fun loc => loc "__overflow" _ 9 _ Overflow.lookup rfl)
      intro w k elapsed ret
      exact CallsEnd.of_returnThread ret ⟨abi,outDF.trans (midDF.trans entryDF),c,v,inner,mid,before,answers,raw,
        kernel,outer,live,child,post,log,answer,value,store ▸ elapsed,timers.afterExpiry elapsed⟩ rfl
    · intro _ _ _ impossible; exact impossible.elim
    · intro _ _ _ impossible; exact impossible.elim
  exact (CallsInvariant.steps (fun loc => loc.enterFn start) path tail_).mono (by omega)

theorem history {a o rs} (p : spec.post a o rs) : ∀ r ∈ rs, replyRule r := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,probe,_⟩ := p
  exact FirstProbe.history probe

end ProvableZdr.Llama2c.ChatLoop.Output.FirstPutchar
