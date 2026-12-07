import ProvableZdr.Llama2c.Musl.Stdio.FflushFrame
import ProvableZdr.Llama2c.Musl.Stdio.FflushOutcome
import ProvableZdr.Llama2c.Musl.Stdio.FflushReset

namespace ProvableZdr.Llama2c.Musl.Stdio.Fflush
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

abbrev History := List (KernelState × Decision)

inductive Result (c : Call) (mid o : Out) : Prop where
  | error (zero : failed mid.store (fp c)) (result : word o.values 0=0xffffffff) (store : o.store=mid.store)
  | success (positive : ¬failed mid.store (fp c)) (result : word o.values 0=0)
      (store : o.store=cleared mid.store (fp c)) (cursors : Reset o.store (fp c))

def PendingPost (c : Call) (first : Bool) (o : Out) (rs : History) : Prop :=
  c.Returns o ∧ NoArmedTimer o.store ∧ ∃ (v : Regs) (a : WriterCase.Activation first) (mid : Out),
    Registers c v ∧ WriterChild c v (pushed c) (WriterCase.caller first a) ∧ WriterCase.ready first a ∧
    WriterCase.post first a mid rs ∧ Result c mid o

def pendingSpec : CallsSpec true where
  Ctx := Call × Bool
  pre a v m := a.1.Holds v m ∧ PendingRoom a.1 a.2
  post a := PendingPost a.1 a.2

theorem pendingReturn {c first v a mid rs} (h : PendingRoom c first) (r : Registers c v)
    (child : WriterChild c v (pushed c) (WriterCase.caller first a)) (ready : WriterCase.ready first a)
    (body : WriterCase.post first a mid rs) :
    ∃ o, ExecWithin image 18 (block 4 Fn.fflush.b4 mid.values mid.store) o ∧ PendingPost c first o rs := by
  obtain ⟨abi,_,nt⟩ := WriterCase.postReturn ready body
  obtain ⟨frame,view,read⟩ := h.afterWriter r child ready body
  have file := WriteRequest.fileAccessOfSpace h.entry.file view
  obtain ⟨w,test,wr⟩ := writerTest (child.resume r abi) file
  by_cases zero : failed mid.store (fp c)
  · rw [ite_eq_left zero] at test
    obtain ⟨o,path,ret,value,store⟩ := errorReturn wr frame
    have chain := (StepsLe.blockAt lookup test (by decide : max 1 (Fn.fflush.counts 4).length≤2)).exec path
    exact ⟨o,chain.mono (by decide),ret,store ▸ nt,v,a,mid,r,child,ready,body,.error zero value store⟩
  · rw [ite_eq_right zero] at test
    obtain ⟨o,path,ret,value,store⟩ := clearReturn h.entry frame view wr read
    have chain := (StepsLe.blockAt lookup test (by decide : max 1 (Fn.fflush.counts 4).length≤2)).exec path
    obtain ⟨back,changed⟩ := (clearFrame mid.store (fp c)).eq
    exact ⟨o,chain,ret,store ▸ changed ▸ nt,v,a,mid,r,child,ready,body,.success zero value store (store ▸ reset file)⟩

theorem WriterChild.retStep {c v m inner o} (h : WriterChild c v m inner) (wr : Writable code m (childSlot c) 8)
    (abi : inner.Returns o) (s : List (Frame KernelData)) :
    Thread.ret image (writeFrames s) o=.next (block 4 Fn.fflush.b4 o.values o.store s) := by
  have tag := abi.1.trans (congrArg (fun r : Ptr => some (⟨64,r⟩ : Value)) (h.guard wr))
  unfold writeFrames; rw [Thread.ret_call,tag,ite_eq_left (by decide),Thread.enter_of_func lookup]; rfl

/-- A nonempty stdout/stderr flush sends its pending buffer to the actual
callback. The stream's post-callback write position determines the C int
returned by musl, including EOF on failure. -/
theorem pendingBudget : ∀ lim, CallsBudgetAt image "fflush" pendingSpec lim 132 := by
  intro lim a v m _ pre s
  rcases a with ⟨c,first⟩
  obtain ⟨⟨rfl,rfl⟩,h⟩ := pre
  obtain ⟨t,w,start,front,regs⟩ := enter h.entry s
  have geometry := pushFrame c
  have file := WriteRequest.fileAccessOfSpace h.entry.file geometry.space
  have wr := geometry.writable (h.entry.room.write 4 (by decide))
  obtain ⟨x,test,xr⟩ := writeTest regs file s
  have dirty : ¬drained (pushed c) (fp c) := by
    unfold drained; rw [pushedField h.entry 40 64 (by decide) (by decide),pushedField h.entry 56 64 (by decide) (by decide)]; exact h.pending
  rw [ite_eq_right dirty] at test
  have target := (pushedField h.entry 72 64 (by decide) (by decide)).trans h.target
  obtain ⟨inner,child,call⟩ := writerDispatch xr file first target wr s
  obtain ⟨a,same,ready⟩ := h.callback x inner xr child
  subst inner
  obtain ⟨u,entered,run⟩ := WriterCase.uniformBudget first 0 a _ _ (Nat.le_refl 0) ⟨⟨rfl,rfl⟩,ready⟩ (writeFrames s)
  rw [entered] at call
  have route := (front.trans (StepsLe.blockAt lookup test (by decide : max 1 (Fn.fflush.counts 2).length≤3))).trans
    (StepsLe.blockAt lookup call (by decide : max 1 (Fn.fflush.counts 3).length≤4))
  obtain ⟨j,cap,path⟩ := route
  obtain ⟨back,store⟩ := (geometry.trans (KeptBytes.store (pushed c) (childSlot c) writePC)).eq
  have input := child.memory.trans store
  refine ⟨t,start,?_⟩
  intro K L tid cur only α obs acc
  have nested : CallsTaskEntry (WriterCase.caller first a).mem tid :=
    (show CallsTaskEntry c.mem tid from ⟨cur,only⟩).of_tasks (by rw [input]) (by rw [input])
  have atEntry := enterFn_store (Thread.Outcome.ofOption_eq_next.mpr entered)
  have tail : CallsSegment L tid obs (CallsEnd (K:=K) image pendingSpec (c,first) s tid obs acc)
      ((if first then 95 else 71)+(18+1)) acc u := by
    apply Calls.resumeOrStop (b:=18) (run K L tid nested.current nested.alone α obs acc) (atEntry ▸ nested)
    · intro mid rs body _
      have abi := WriterCase.postReturn ready body
      obtain ⟨o,path,out⟩ := pendingReturn h xr child ready body
      refine ⟨_,child.retStep wr abi.1 s,?_⟩
      apply CallReturn.segment path rfl s abi.2.2 (fun loc => loc "fflush" _ 4 _ lookup rfl)
      intro u ret; exact CallsEnd.of_returnThread ret out rfl
    · intro u rs stop impossible; exact impossible.elim
    · intro u rs fault impossible; exact impossible.elim
  apply (CallsInvariant.steps (fun loc => loc.enterFn start) path tail).mono
  split <;> omega

theorem pendingContract : SatisfiesCalls image "fflush" pendingSpec := fun N => ⟨132,pendingBudget N⟩

end ProvableZdr.Llama2c.Musl.Stdio.Fflush
