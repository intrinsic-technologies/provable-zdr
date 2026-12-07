import ProvableZdr.Llama2c.Musl.Stdio.ExitWalk

namespace ProvableZdr.Llama2c.Musl.Stdio.Exit
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

/-- musl's exit routine visits at most two heap FILEs and then stdin,
stdout and stderr. Its last close_file returns directly to the original
caller. The returned trace lists the writer replies in visit order. -/
theorem budget (limit : Nat) : CallsBudgetAt image "__stdio_exit" spec limit 619 := by
  intro a v m _ pre s
  change Context at a
  obtain ⟨⟨rfl,rfl⟩,h⟩ := pre
  obtain ⟨t,w,ent,front,live,ax⟩ := enter h.entry s
  have view := lockedView a.caller a.files
  obtain ⟨rd,value⟩ := h.initial.head
  have member : ListAdd.head∈externalCells a.files := by simp [externalCells]
  obtain ⟨u,read,reg,ptr⟩ := head live ax (view.readable rd) ((view.external h.initial member rd).trans value) s
  have frontSteps := front.trans read
  obtain ⟨j,cost,steps⟩ := frontSteps
  refine ⟨t,ent,?_⟩
  intro K L tid cur alone α obs base
  have keepTask {x y : KernelData} {writes} (fr : KeptBytes x y writes) (task : CallsTaskEntry x tid) :
      CallsTaskEntry y tid := by obtain ⟨back,rfl⟩ := fr.eq; exact task.of_tasks rfl rfl
  have task := keepTask (lockFrame a.caller) (show CallsTaskEntry a.caller.mem tid from ⟨cur,alone⟩)
  have loop := walk (L:=L) obs base s a h a.files [] rfl Visits.start view reg ptr task
  simp only [callsObserved,List.flatMap_nil,List.append_nil] at loop
  have two := h.two
  exact (CallsInvariant.steps (fun loc => loc.enterFn ent) steps loop).mono (by omega)

theorem contract : SatisfiesCalls image "__stdio_exit" spec := fun lim => ⟨619,budget lim⟩

end ProvableZdr.Llama2c.Musl.Stdio.Exit
