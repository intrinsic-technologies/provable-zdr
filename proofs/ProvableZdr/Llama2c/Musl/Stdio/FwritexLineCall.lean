import ProvableZdr.Llama2c.Musl.Stdio.FwritexLineReturn

namespace ProvableZdr.Llama2c.Musl.Stdio.Fwritex
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

theorem LineChild.retStep {c v n m inner o} (h : LineChild c n v m inner) (wr : Writable code m (childSlot c) 8)
    (abi : inner.Returns o) (s : List (Frame KernelData)) :
    Thread.ret image (lineFrames s) o=.next (block 15 Fn.__fwritex.b15 o.values o.store s) := by
  have tag := abi.1.trans (congrArg (fun r : Ptr => some (⟨64,r⟩ : Value)) (h.guard wr))
  unfold lineFrames; rw [Thread.ret_call,tag,ite_eq_left (by decide),Thread.enter_of_func lookup]; rfl

/-- Every accepted reply to the callback at 0x408cbc is followed through
RET. Failure returns zero. Success copies just the bytes after the last LF
to the current FILE buffer and returns the entire request length. -/
theorem lineBudget : ∀ lim, CallsBudgetAt image "__fwritex" lineSpec lim (10*lim+180) := by
  intro lim a v m sz pre s
  rcases a with ⟨c,first⟩
  obtain ⟨⟨rfl,rfl⟩,h⟩ := pre
  obtain ⟨t,w,start,front,regs,_,idx⟩ := fittingEntry h.toFitting s
  rw [ite_eq_left ⟨h.line,h.nonempty⟩] at front
  have geometry := setupFrame c
  have wr := geometry.writable (h.entry.room.write 6 (by decide))
  have accessible := WriteRequest.fileAccessOfSpace h.entry.file geometry.space
  obtain ⟨inner,child,call⟩ := lineDispatch regs (idx h.line) accessible first h.target wr s
  obtain ⟨a,same,ready⟩ := h.callback w inner regs child
  subst inner
  obtain ⟨u,entered,run⟩ := WriterCase.directedBudget first 0 a _ _ (Nat.le_refl 0) ⟨⟨rfl,rfl⟩,ready⟩ (lineFrames s)
  change Thread.enterFn image (writer first) (WriterCase.caller first a).args (WriterCase.caller first a).mem (lineFrames s)=some u at entered
  rw [entered] at call
  have route := front.trans (StepsLe.blockAt lookup call (by decide : max 1 (Fn.__fwritex.counts 14).length≤4))
  obtain ⟨j,cap,path⟩ := route
  have fr := geometry.trans (KeptBytes.store (setup c) (childSlot c) linePC)
  obtain ⟨back,store⟩ := fr.eq
  have input := child.memory.trans store
  refine ⟨t,start,?_⟩
  intro K L tid cur only α obs acc
  have nested : CallsTaskEntry (WriterCase.caller first a).mem tid :=
    (show CallsTaskEntry c.mem tid from ⟨cur,only⟩).of_tasks (by rw [input]) (by rw [input])
  have atEntry := enterFn_store (Thread.Outcome.ofOption_eq_next.mpr entered)
  have tail : CallsSegment L tid obs (CallsEnd (K:=K) image lineSpec (c,first) s tid obs acc)
      ((if first then 95 else 71)+(4*(count c).toNat+32+1)) acc u := by
    apply Calls.resumeOrStop (b:=4*(count c).toNat+32) (run K L tid nested.current nested.alone α obs acc) (atEntry ▸ nested)
    · intro mid rs post _
      obtain ⟨behavior,flag⟩ := post
      have result := WriterCase.postReturn ready behavior
      obtain ⟨o,path,out⟩ := lineReturn h regs (idx h.line) child ready behavior flag
      refine ⟨_,child.retStep wr result.1 s,?_⟩
      apply CallReturn.segment path rfl s result.2.2 (fun loc => loc "__fwritex" _ 15 _ lookup rfl)
      intro u ret; exact CallsEnd.of_returnThread ret out rfl
    · intro u rs stop impossible; exact impossible.elim
    · intro u rs fault impossible; exact impossible.elim
  change (count c).toNat≤lim at sz
  change j≤6*(count c).toNat+48+4 at cap
  apply (CallsInvariant.steps (fun loc => loc.enterFn start) path tail).mono
  split <;> omega

theorem lineContract : SatisfiesCalls image "__fwritex" lineSpec := fun N => ⟨_,lineBudget N⟩

end ProvableZdr.Llama2c.Musl.Stdio.Fwritex
