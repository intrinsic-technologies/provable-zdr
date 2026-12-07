import ProvableZdr.Llama2c.Musl.Stdio.FwritexDirect
import ProvableZdr.Llama2c.Musl.Stdio.WriterFrame
import ProvableZdr.Llama2c.Musl.Stdio.FwriteBuffered

namespace ProvableZdr.Llama2c.Musl.Stdio.Fwrite
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

structure DirectRoom (c : Call) (first : Bool) : Prop where
  entry : Entry c
  ret : c.Returnable
  core : ∀ inner, Child c inner → Fwritex.DirectReady inner first
  setup : ∀ inner, Child c inner → ∀ i : Fgets.Slot, i.val≤6 → ∀ w∈Fwritex.setupWrites inner,
    Apart inner.mem (slot c i) 8 w.1 w.2
  writer : ∀ inner, Child c inner → ∀ a : WriterCase.Activation first,
    Fwritex.TailChild inner (WriterCase.caller first a) (Fwritex.setup inner) → WriterCase.ready first a →
    ∀ i : Fgets.Slot, i.val≤6 → WriterCase.Away first a (slot c i) 8

theorem DirectRoom.boundary {c first inner o rs} (h : DirectRoom c first) (child : Child c inner)
    (post : Fwritex.DirectPost inner first o rs) : Boundary c inner o := by
  obtain ⟨abi,n,nt,a,tail,ready,effect⟩ := post
  have b := WriterCase.keeps ready effect
  have frame := (child.exitFrame h.entry h.ret).kept (Fwritex.setupFrame inner) (h.setup inner child)
  have view := b.1.trans (congrArg Memory.space tail.memory)
  refine ⟨abi,?_,⟨?_,?_,frame.low⟩,nt⟩
  · rcases n with z|all
    · rw [z]; exact Nat.zero_le _
    · rw [all,show Fwritex.count inner=total c from child.count]; exact Nat.le_refl _
  · intro i hi; exact ⟨(frame.read i hi).1,Accessible.of_space' view (frame.read i hi).2⟩
  · intro i hi
    have kept := b.2 (slot c i) 64 (frame.read i hi).1 (h.writer _ child _ tail ready i hi)
    rw [tail.memory] at kept
    exact kept.trans (frame.saved i hi)

def DirectPost (c : Call) (first : Bool) (o : Out) (rs : Fwritex.Log) : Prop :=
  c.Returns o ∧ (word o.values 0=0 ∨ word o.values 0=items c) ∧
  ∃ inner mid, Child c inner ∧ Fwritex.DirectPost inner first mid rs ∧
    word o.values 0=resultItems c (word mid.values 0) ∧ o.store=mid.store

def directSpec : CallsSpec true where
  Ctx := Call × Bool
  pre a v m := a.1.Holds v m ∧ DirectRoom a.1 a.2
  post a := DirectPost a.1 a.2

private theorem itemsReturned {c inner mid first rs} (child : Child c inner) (post : Fwritex.DirectPost inner first mid rs) :
    resultItems c (word mid.values 0)=0 ∨ resultItems c (word mid.values 0)=items c := by
  unfold resultItems
  split
  · exact .inr rfl
  · rcases post.2.1 with z|full
    · rw [z]; simp
    · exact False.elim (by rename_i ne; exact ne (full.trans child.count).symm)

/-- Public fwrite when the input exceeds the whole current room. The
actual callback either writes the complete product or yields zero items.
The returned observation list includes the first-use ioctl when applicable. -/
theorem directBudget : ∀ N, CallsBudgetAt image "fwrite" directSpec N 189 := by
  intro N a v m _ hp s
  rcases a with ⟨c,first⟩
  obtain ⟨⟨rfl,rfl⟩,h⟩ := hp
  obtain ⟨t,inner,enter,child,call⟩ := Fwrite.enter c h.entry s
  obtain ⟨u,entered,body⟩ := Fwritex.directBudget 0 (inner,first) _ _ (Nat.le_refl 0) ⟨⟨rfl,rfl⟩,h.core _ child⟩ (frames s)
  obtain ⟨j,cap,steps⟩ := call u entered
  obtain ⟨back,store⟩ := child.frame.eq
  refine ⟨t,enter,?_⟩
  intro K L tid cur only α obs acc
  have nested : CallsTaskEntry inner.mem tid := (show CallsTaskEntry c.mem tid from ⟨cur,only⟩).of_tasks (by rw [store]) (by rw [store])
  have entryStore := enterFn_store (Thread.Outcome.ofOption_eq_next.mpr entered)
  have tail : CallsSegment L tid obs (CallsEnd (K:=K) image directSpec (c,first) s tid obs acc) (150+(16+1)) acc u := by
    apply Calls.resumeOrStop (b:=16) (body K L tid nested.current nested.alone α obs acc) (entryStore ▸ nested)
    · intro mid rs post _
      have b := h.boundary child post
      obtain ⟨o,path,abi,result,mem⟩ := finish (child.resume b.abi) b.frame b.amount
      refine ⟨_,returnStep child h.entry b.abi s,?_⟩
      apply CallReturn.segment path rfl s b.unarmed (fun loc => loc "fwrite" _ 3 _ lookup rfl)
      intro w done_
      exact CallsEnd.of_returnThread done_ ⟨abi,result ▸ itemsReturned child post,inner,mid,child,post,result,mem⟩ rfl
    · intro w log stopped impossible; exact impossible.elim
    · intro w log fault impossible; exact impossible.elim
  exact (CallsInvariant.steps (fun loc => loc.enterFn enter) steps tail).mono (by omega)

theorem directContract : SatisfiesCalls image "fwrite" directSpec := fun N => ⟨_,directBudget N⟩

end ProvableZdr.Llama2c.Musl.Stdio.Fwrite
