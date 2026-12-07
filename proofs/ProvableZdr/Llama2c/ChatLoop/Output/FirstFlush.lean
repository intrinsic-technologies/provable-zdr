import ProvableZdr.Llama2c.ChatLoop.Output.FlushWriter
import ProvableZdr.Llama2c.ChatLoop.Output.FirstBoundary

namespace ProvableZdr.Llama2c.ChatLoop.Output.FirstFlush
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Musl.Stdio Musl.Stdio.Fflush Img PipeWrite StackWords

structure Room (a : FirstProbe.Context) : Prop where
  entry : Fflush.Entry a.caller
  ret : a.caller.Returnable
  pending : ¬drained a.caller.mem (fp a.caller)
  read : consumed a.caller.mem (fp a.caller)
  target : field a.caller.mem (fp a.caller) 72 64=link "__stdout_write"
  timers : VisitTimers a.epoch a.caller.mem
  callback : ∀ v inner, Registers a.caller v → WriterChild a.caller v (pushed a.caller) inner →
    FirstProbe.Room (a.atCall inner)
  saved : ∀ v inner, Registers a.caller v → WriterChild a.caller v (pushed a.caller) inner →
    ∀ probeBefore m deep, FirstProbe.Probed (a.atCall inner) probeBefore m →
    StdoutWrite.Child inner Syscalls.Errno.ENOTTY.result m deep →
    ∀ i : Fflush.Slot, i.val≤3 → ∀ r ∈ StdoutWrite.writes inner ++ WriteRequest.footprint deep, Apart inner.mem (slot a.caller i) 8 r.1 r.2
  cursors : ∀ v inner, Registers a.caller v → WriterChild a.caller v (pushed a.caller) inner →
    ∀ probeBefore m deep, FirstProbe.Probed (a.atCall inner) probeBefore m →
    StdoutWrite.Child inner Syscalls.Errno.ENOTTY.result m deep →
    ∀ off ∈ [8,16], ∀ r ∈ StdoutWrite.writes inner ++ WriteRequest.preciseWrites deep,
      Apart inner.mem (fp a.caller+BitVec.ofNat 64 off) 8 r.1 r.2

/-- The outer return retains the callback transcript, raw reply, return value,
    FILE reset on success, and the final timer history. -/
def spec : CallsSpec true where
  Ctx := FirstProbe.Context
  pre a v m := a.caller.Holds v m ∧ Room a
  post a o rs := a.caller.Returns o ∧ o.values[22]=a.caller.args[22] ∧
    ∃ v inner mid native before answers raw kernel,
      Registers a.caller v ∧ WriterChild a.caller v (pushed a.caller) inner ∧
      FirstProbe.spec.post (a.atCall inner) mid rs ∧ (before,.reply answers) ∈ rs ∧ WriteAnswer before answers raw kernel ∧
      Fflush.Result a.caller mid native ∧ o.values=native.values ∧ TimersExpired native.store o.store ∧ VisitTimers kernel o.store

theorem budget (limit : Nat) : CallsBudgetAt image "fflush" spec limit 132 := by
  rintro a _ _ _ ⟨⟨rfl,rfl⟩,h⟩ stack
  obtain ⟨t,x,inner,start,xr,child,call⟩ := flushToWriter true stack h.entry h.pending h.target
  have ready := h.callback x inner xr child
  obtain ⟨u,entered,run⟩ := FirstProbe.budget 0 (a.atCall inner) inner.args inner.mem (Nat.le_refl 0)
    ⟨⟨rfl,rfl⟩,ready⟩ (writeFrames stack)
  have route := call u entered
  have entryDF := Direction.toChild start entered route
  obtain ⟨j,cap,path⟩ := route
  obtain ⟨_,eq⟩ := ((pushFrame a.caller).trans (KeptBytes.store (pushed a.caller) (childSlot a.caller) writePC)).eq
  have mem := child.memory.trans eq
  refine ⟨_,start,?_⟩
  intro K L tid cur only α obs acc
  have task : CallsTaskEntry inner.mem tid := (show CallsTaskEntry a.caller.mem tid from ⟨cur,only⟩).of_tasks
    (by rw [mem]) (by rw [mem])
  have tail_ : CallsSegment L tid obs (CallsEnd (K:=K) image spec a stack tid obs acc) (95+(18+1)) acc u := by
    apply Calls.resumeOrStop (b:=18) (run K L tid task.current task.alone α obs acc)
      (enterFn_store (Thread.Outcome.ofOption_eq_next.mpr entered) ▸ task)
    · intro mid rs post _
      obtain ⟨probeBefore,m,deep,before,answers,raw,kernel,probed,_,sub,log,answer,boundary⟩ := FirstProbe.boundary ready post
      obtain ⟨back,native,ep,abi,result,timers⟩ := flushAfterWriterFrame stack h.entry h.ret xr child h.timers h.read
        boundary (h.saved x inner xr child probeBefore m deep probed sub) (h.cursors x inner xr child probeBefore m deep probed sub)
      have outDF := Compute.Forward.Run.returnedDF ProvableZdr.Llama2c.Basic.Direction.frozen Fflush.lookup
        (b:=4) (body:=Fn.fflush.b4 place_fflush) rfl ep
      have midDF : mid.values[22]=inner.args[22] := post.2.1
      refine ⟨_,back,?_⟩
      apply CallReturn.segmentReturning ep rfl stack (fun loc => loc "fflush" _ 4 _ Fflush.lookup rfl)
      intro w k elapsed ret
      exact CallsEnd.of_returnThread ret ⟨abi,outDF.trans (midDF.trans entryDF),x,inner,mid,native,before,answers,raw,
        kernel,xr,child,post,log,answer,result,rfl,elapsed,timers.afterExpiry elapsed⟩ rfl
    · intro _ _ _ impossible; exact impossible.elim
    · intro _ _ _ impossible; exact impossible.elim
  exact (CallsInvariant.steps (fun loc => loc.enterFn start) path tail_).mono (by omega)

theorem history {a o rs} (p : spec.post a o rs) : ∀ r ∈ rs, replyRule r := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,probe,_⟩ := p
  exact FirstProbe.history probe

end ProvableZdr.Llama2c.ChatLoop.Output.FirstFlush
