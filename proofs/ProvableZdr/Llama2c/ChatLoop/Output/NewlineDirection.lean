import ProvableZdr.Llama2c.ChatLoop.Output.Direction
import ProvableZdr.Llama2c.ChatLoop.Output.NewlineCost
import ProvableZdr.Llama2c.Musl.Stdio.WriterCaseDirection

namespace ProvableZdr.Llama2c.ChatLoop.Output.Newline
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Musl.Stdio

abbrev bufferedCalls := Output.Direction.pureCalls Putchar.spec Call.args
abbrev slowCalls := Output.Direction.pureCalls Putchar.slowBufferSpec Call.args
abbrev writerCalls := Musl.Stdio.withDirection Putchar.writeSpec Prod.fst
abbrev overflowCalls := Musl.Stdio.withDirection Overflow.writeSpec Prod.fst

theorem bufferedBudget (limit : Nat) : CallsBudgetAt image "putchar" bufferedCalls limit 13 :=
  Output.Direction.pureBudget Putchar.within (fun _ _ _ h => h.1.1) limit

theorem slowBudget (limit : Nat) : CallsBudgetAt image "putchar" slowCalls limit 57 :=
  Output.Direction.pureBudget Putchar.slowBufferWithin (fun _ _ _ h => h.1.1) limit

open Overflow in
/-- The concrete writer preserves DF even if it accepts only part of the
    pending buffer. The seven-instruction __overflow suffix may return EOF. -/
theorem overflowBudget : ∀ N, CallsBudgetAt image "__overflow" overflowCalls N 145 := by
  intro lim a v m _ hp s
  rcases a with ⟨c,first⟩
  obtain ⟨⟨rfl,rfl⟩,h⟩ := hp
  obtain ⟨t,w,start,front,r,_⟩ := choose h.entry h.allowed s
  rw [ite_eq_left h.send] at front
  have geometry := setupFrame c
  have wr := geometry.writable (h.entry.room.write 4 (by decide))
  have file := WriteRequest.fileAccessOfSpace h.entry.file geometry.space
  obtain ⟨inner,child,call⟩ := writerDispatch r file first h.target wr s
  obtain ⟨a,same,ready⟩ := h.callback w inner r child
  subst inner
  obtain ⟨u,entered,run⟩ := WriterCase.directedBudget first 0 a _ _ (Nat.le_refl 0) ⟨⟨rfl,rfl⟩,ready⟩ (writeFrames s)
  rw [entered] at call
  have route := front.trans (StepsLe.blockAt lookup call (by decide : max 1 (Fn.__overflow.counts 8).length≤4))
  have before := Output.Direction.toChild start entered route
  obtain ⟨j,cap,path⟩ := route
  obtain ⟨_,store⟩ := (geometry.trans (KeptBytes.store (setup c) (childSlot c) writePC)).eq
  have input := child.memory.trans store
  refine ⟨t,start,?_⟩
  intro K L tid cur only α obs acc
  have nested : CallsTaskEntry (WriterCase.caller first a).mem tid :=
    (show CallsTaskEntry c.mem tid from ⟨cur,only⟩).of_tasks (by rw [input]) (by rw [input])
  have atEntry := enterFn_store (Thread.Outcome.ofOption_eq_next.mpr entered)
  have tail : CallsSegment L tid obs (CallsEnd (K:=K) image overflowCalls (c,first) s tid obs acc) ((if first then 95 else 71)+(7+1)) acc u := by
    apply Calls.resumeOrStop (b:=7) (run K L tid nested.current nested.alone α obs acc) (atEntry ▸ nested)
    · rintro mid rs ⟨body,df⟩ _
      have result := WriterCase.postReturn ready body
      obtain ⟨o,path,out⟩ := writeReturn h r child ready body
      have flag := Compute.Forward.Run.returnedDF ProvableZdr.Llama2c.Basic.Direction.frozen lookup (b:=9) (body:=Fn.__overflow.b9 place___overflow) rfl path
      refine ⟨_,child.retStep wr result.1 s,?_⟩
      apply CallReturn.segment path rfl s result.2.2 (fun loc => loc "__overflow" _ 9 _ lookup rfl)
      intro u ret; exact CallsEnd.of_returnThread ret ⟨out,flag.trans (df.trans before)⟩ rfl
    · intro u rs stop impossible; exact impossible.elim
    · intro u rs fault impossible; exact impossible.elim
  apply (CallsInvariant.steps (fun loc => loc.enterFn start) path tail).mono
  split <;> omega

open Putchar in
/-- Putchar tail-calls __overflow on the unchanged hardware stack. -/
theorem writerBudget : ∀ N, CallsBudgetAt image "putchar" writerCalls N 157 := by
  intro lim a v m _ pre s
  rcases a with ⟨c,first⟩
  obtain ⟨⟨rfl,rfl⟩,h⟩ := pre
  obtain ⟨t,inner,start,child,go⟩ := dispatch h.file h.rep h.slow s
  obtain ⟨u,entered,body⟩ := overflowBudget 0 (inner,first) _ _ (Nat.le_refl 0) ⟨⟨rfl,rfl⟩,h.core inner child⟩ s
  have before := Output.Direction.toChild start entered (go u entered)
  obtain ⟨j,cap,path⟩ := go u entered
  refine ⟨t,start,?_⟩
  intro K L tid cur only α obs acc
  have nested : CallsTaskEntry inner.mem tid := child.memory ▸ (show CallsTaskEntry c.mem tid from ⟨cur,only⟩)
  have segment := Calls.mapEnd (body K L tid nested.current nested.alone α obs acc)
    (Q:=fun observed u => CallsEnd image writerCalls (c,first) s tid obs acc observed u K) (by
      intro observed end_ endpoint
      rcases endpoint with ((⟨F,o,rs,found,last,stack,what,post,log⟩|⟨_,_,impossible,_⟩)|⟨_,_,impossible,_⟩)
      · exact CallsEnd.of_returnThread ⟨F,found,last,stack,what⟩ ⟨finishWrite child post.1,post.2.trans before⟩ log
      · exact impossible.elim
      · exact impossible.elim)
  exact (CallsInvariant.steps (fun loc => loc.enterFn start) path segment).mono (by omega)

end ProvableZdr.Llama2c.ChatLoop.Output.Newline
