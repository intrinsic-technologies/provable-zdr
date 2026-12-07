import ProvableZdr.Llama2c.Musl.Stdio.FcloseFinish

namespace ProvableZdr.Llama2c.Musl.Stdio.Fclose
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

/-- The two drained release FILEs close and free through the actual public
fclose. The bound adds 135 decisions to the public free budget. -/
theorem budget {tid limit n} (free : CallsBudgetAt image "free" (Mallocng.freeSpec (FileHeap.rule tid)) limit n) :
    CallsBudgetAt image "fclose" (spec tid) limit (n+135) := by
  intro a v m bound pre s
  obtain ⟨⟨rfl,rfl⟩,current,h⟩ := pre
  obtain ⟨t,f,cb,u,ent,enter,path,flush,close,bp,dfCb⟩ := startDF h.start s
  have ready := h.close f cb flush close
  have activation : Close.spec.pre (a.cb cb) cb.args cb.mem := ⟨⟨rfl,rfl⟩,ready⟩
  obtain ⟨g,callee,run⟩ := Close.budget limit (a.cb cb) cb.args cb.mem bound activation (frame 3 closePC::s)
  have same := Option.some.inj (enter.symm.trans callee); subst g
  refine ⟨t,ent,?_⟩
  intro K L id cur alone α obs base
  have eq := Option.some.inj (cur.symm.trans current); subst id
  have tasks := startTask (show CallsTaskEntry a.caller.mem tid from ⟨cur,alone⟩) flush close
  have tail_ : CallsSegment L tid obs (CallsEnd (K:=K) image (spec tid) a s tid obs base) (29+(n+65)) base u := by
    apply (run K L tid tasks.current tasks.alone α obs base).thenNext (b:=n+65)
    intro events state end_
    rcases end_ with ((⟨F,mid,rs,hf,last,stack,out_,post,rfl⟩ | ⟨_,_,stop,_⟩) | ⟨_,_,fault,_⟩)
    · have returned : ReturnThread image (frame 3 closePC::s) mid state := ⟨F,hf,last,stack,out_⟩
      have wr := (h.start.callback f flush).2.2
      have ret : cb.Returns mid := post.1
      have res := close.closeResume wr ret s
      have reg := close.live ret
      have status := ret.2.2.2.1.trans bp
      have out := closedTask ready post tasks
      have after_ := releaseBudget (L:=L) obs base s free bound h (show ClosedAt a tid mid rs from ⟨⟨f,cb,flush,close,bp,post⟩,closedRecord post tasks.current⟩)
        reg status post.2.1 (post.df.trans dfCb) out.1 out.2
      exact CallsStep.step (returned.step.trans res) after_
    · exact False.elim stop
    · exact False.elim fault
  obtain ⟨j,cap,steps⟩ := path
  exact (CallsInvariant.steps (fun loc => loc.enterFn ent) steps tail_).mono (by omega)

theorem contract {tid} (heap : Mallocng.HeapContracts image (FileHeap.rule tid)) :
    SatisfiesCalls image "fclose" (spec tid) := by
  intro limit; obtain ⟨n,run⟩ := FileHeap.freePublic heap limit; exact ⟨n+135,budget run⟩

end ProvableZdr.Llama2c.Musl.Stdio.Fclose
