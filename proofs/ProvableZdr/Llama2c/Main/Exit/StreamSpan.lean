import ProvableZdr.Llama2c.Main.Exit.StreamKernel
import ProvableZdr.Llama2c.Main.Exit.Span

namespace ProvableZdr.Llama2c.Main.Exit

open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Spec Composition Composition.CallLegs

/-- Run the certified native FILE span under the decision game. At its end
    the caller gets the actual machine store, including intervening expiries,
    with the selected space and physical bytes of the original endpoint. -/
theorem Span.stream {l : Launch} {used n t u suffix} (span : Span n t u)
    (resume : ∀ {y : State image}, Agrees instrs.lifting y → Running y l.tid (u.withStore y.machine.external) →
      TravelReady l y.machine → StreamKernel l used y.machine →
      y.machine.external.currentSpace? = u.cursor.store.currentSpace? → y.machine.external.backing = u.cursor.store.backing →
      ExitPath l y.machine (suffix+armedCount y.machine.external))
    {x : State image} (ag : Agrees instrs.lifting x) (run : Running x l.tid t)
    (ready : TravelReady l x.machine) (kernel : StreamKernel l used x.machine) :
    ExitPath l x.machine (n+suffix+armedCount x.machine.external) := by
  let done_ := fun v : Thread KernelData => v = u.withStore v.cursor.store ∧
    v.cursor.store.currentSpace? = u.cursor.store.currentSpace? ∧ v.cursor.store.backing = u.cursor.store.backing
  have last_ : done_ u := ⟨by obtain ⟨fn,b,i,⟨v,body,m⟩,rs⟩ := u; rfl,rfl,rfl⟩
  obtain ⟨k,bound,path⟩ := span.withTail (.stop last_)
  refine path.toCutKeeping (Q:=StreamKernel l used) (suffix:=suffix) ?_ (fun h w => h.after w)
    (fun dl tm h found target => h.expired dl tm found target) ?_ ag run ready kernel _ ?_
  · rintro v f st dl tm ⟨eq,space,back⟩
    refine ⟨?_,space,back⟩
    have h := congrArg (fun th : Thread KernelData => th.withStore (expiredKernel v.cursor.store f st dl tm)) eq
    apply h.trans
    obtain ⟨fn,b,i,⟨val,body,m⟩,rs⟩ := u; rfl
  · rintro y v agrees running facts held ⟨eq,space,back⟩
    obtain ⟨task,found,phase⟩ := running.user
    have store := ((agrees.tasks l.tid _ running.position).user found phase).2.2.2.2.2
    rw [store] at eq space back
    exact resume agrees (eq ▸ running) facts held space back
  · change 0+k+suffix+armedCount x.machine.external ≤ _
    omega

end ProvableZdr.Llama2c.Main.Exit
