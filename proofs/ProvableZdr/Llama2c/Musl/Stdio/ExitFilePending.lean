import ProvableZdr.Llama2c.Musl.Stdio.ExitFileFrame
import ProvableZdr.Llama2c.Musl.Stdio.CallReturn
import ProvableZdr.Llama2c.Calls.Segments

namespace ProvableZdr.Llama2c.Musl.Stdio.ExitFile
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

abbrev History := List (KernelState × Decision)
abbrev Out := CFG.Output Value KernelData Reg.count

def PendingPost (c : Call) (first : Bool) (o : Out) (rs : History) : Prop :=
  c.Returns o ∧ ∃ v a mid, Live c v ∧ WriterChild c v (pushed c) (WriterCase.caller first a) ∧
    WriterCase.ready first a ∧ WriterCase.post first a mid rs ∧ o.store=mid.store

def pendingSpec : CallsSpec true where
  Ctx := Call × Bool
  pre p v m := p.1.Holds v m ∧ PendingRoom p.1 p.2
  post p o rs := PendingPost p.1 p.2 o rs

theorem pendingReturn {c first v a mid rs} (h : PendingRoom c first) (r : Live c v)
    (child : WriterChild c v (pushed c) (WriterCase.caller first a)) (ready : WriterCase.ready first a)
    (body : WriterCase.post first a mid rs) : ∃ o, ExecWithin image 6 (block 4 Fn.close_file.b4 mid.values mid.store) o ∧ PendingPost c first o rs := by
  have back := child.live r (WriterCase.postReturn ready body).1
  obtain ⟨f,view,empty⟩ := h.afterWriter r child ready body
  obtain ⟨u,branch,live,_,_⟩ := readTest (m:=mid.store) back (WriteRequest.fileAccessOfSpace h.entry.access view) []
  rw [ite_eq_left empty] at branch
  obtain ⟨o,done_,ret,store⟩ := finish f live
  exact ⟨o,(StepsLe.blockAt lookup branch (n:=4) (by decide)).exec done_,ret,v,a,mid,r,child,ready,body,store⟩

/-- On a dirty output FILE the exit helper calls the installed write function
with zero new bytes. Its exact ioctl/writev history reaches the caller. -/
theorem pendingBudget : ∀ lim, CallsBudgetAt image "close_file" pendingSpec lim 116 := by
  intro lim a v m _ pre s
  rcases a with ⟨c,first⟩
  obtain ⟨⟨rfl,rfl⟩,h⟩ := pre
  obtain ⟨t,w,start,front,regs⟩ := enter h.entry s
  have geometry := pushFrame c
  have file := WriteRequest.fileAccessOfSpace h.entry.access geometry.space
  have wr := geometry.writable (show Writable code c.mem (childSlot c) 8 from h.stack.write 2 (by decide))
  obtain ⟨x,test,xr⟩ := writeTest (m:=pushed c) regs file s
  have dirty : ¬drained (pushed c) (fp c) := by
    unfold drained; rw [h.entry.pushedField 40 64 (by decide) (by decide),h.entry.pushedField 56 64 (by decide) (by decide)]; exact h.dirty
  rw [ite_eq_right dirty] at test
  have target := (h.entry.pushedField 72 64 (by decide) (by decide)).trans h.target
  obtain ⟨inner,child,call⟩ := writerDispatch xr file first target wr s
  obtain ⟨a,same,ready⟩ := h.callback x inner xr child
  subst inner
  obtain ⟨u,entered,run⟩ := WriterCase.uniformBudget first 0 a _ _ (Nat.le_refl 0) ⟨⟨rfl,rfl⟩,ready⟩ (writeFrames s)
  rw [entered] at call
  have route := (front.trans (StepsLe.blockAt lookup test (by decide : max 1 (Fn.close_file.counts 2).length≤3))).trans
    (StepsLe.blockAt lookup call (by decide : max 1 (Fn.close_file.counts 3).length≤4))
  obtain ⟨j,cap,path⟩ := route
  obtain ⟨back,store⟩ := (geometry.trans (KeptBytes.store (pushed c) (childSlot c) writePC)).eq
  have input := child.memory.trans store
  refine ⟨t,start,?_⟩
  intro K L tid cur only α obs acc
  have nested : CallsTaskEntry (WriterCase.caller first a).mem tid :=
    (show CallsTaskEntry c.mem tid from ⟨cur,only⟩).of_tasks (by rw [input]) (by rw [input])
  have atEntry := enterFn_store (Thread.Outcome.ofOption_eq_next.mpr entered)
  have tail : CallsSegment L tid obs (CallsEnd (K:=K) image pendingSpec (c,first) s tid obs acc)
      ((if first then 95 else 71)+(6+1)) acc u := by
    apply Calls.resumeOrStop (b:=6) (run K L tid nested.current nested.alone α obs acc) (atEntry ▸ nested)
    · intro mid rs body _
      have abi := WriterCase.postReturn ready body
      obtain ⟨o,path,out⟩ := pendingReturn h xr child ready body
      refine ⟨_,child.retStep wr abi.1 s,?_⟩
      apply CallReturn.segment path rfl s abi.2.2 (fun loc => loc "close_file" _ 4 _ lookup rfl)
      intro u ret; exact CallsEnd.of_returnThread ret out rfl
    · intro u rs stop impossible; exact impossible.elim
    · intro u rs fault impossible; exact impossible.elim
  apply (CallsInvariant.steps (fun loc => loc.enterFn start) path tail).mono
  split <;> omega

theorem pendingContract : SatisfiesCalls image "close_file" pendingSpec := fun N => ⟨116,pendingBudget N⟩

end ProvableZdr.Llama2c.Musl.Stdio.ExitFile
