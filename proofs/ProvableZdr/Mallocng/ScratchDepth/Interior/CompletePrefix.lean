import ProvableZdr.Mallocng.ScratchDepth.Interior.Boundary

namespace ProvableZdr.Mallocng.ScratchDepth.Interior

open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM

variable {img : Image KernelData} {G : Image.Instrs engineMachine img} {α : Type}

/-- From an agreeing running state, the observations already accumulated by
    the call walk extend to a list satisfying its endpoint predicate. -/
theorem complete_prefix {tid obs keep} {Q : List α → Thread KernelData → Prop} {n acc t}
    (walk : CallSteps G.lifting tid obs keep Q n acc t) {x : State img} (ag : Agrees G.lifting x)
    (running : Running x tid t) (only : OnlyTask x.machine tid) :
    ∃ suffix final, Q (acc ++ suffix) final := by
  induction walk generalizing x with
  | stop final => exact ⟨[],_,by simpa using final⟩
  | step next more ih =>
    obtain ⟨y,go,run',ag'⟩ := G.run_step next ag running {}
    rcases ag.lone_running G running only next (.run {}) with bad | ⟨bad,_⟩ |
      ⟨i,z,eqn,step,_,_,solo,_⟩ | ⟨_,_,bad,_⟩ | ⟨_,bad,_⟩ | ⟨_,_,bad,_⟩ | ⟨_,bad,_⟩
    · rw [go] at bad; contradiction
    · contradiction
    · cases eqn
      rw [go] at step
      cases step
      exact ih ag' run' solo
    all_goals contradiction
  | @call n acc th args m f F site cont stack P stable next syscall ready reply more ih =>
    obtain ⟨y,go,ag',phase,regs,pending,num,live⟩ := ag.run_call G running next syscall {}
    obtain ⟨task,hit,user⟩ := running.user
    have store := ((ag.tasks tid _ running.position).user hit user).2.2.2.2.2
    have atCall : CallAt G.lifting tid args F f site cont stack P y regs x.machine.external :=
      ⟨ag',pending,num,live,(TaskAlone.phaseChanged only phase),store ▸ ready,phase⟩
    have replies := reply _ _ _ atCall
    obtain ⟨answers,z,ok⟩ := replies.some
    rcases replies.every answers with rejected | ⟨z',u,step,hr,solo,_,_⟩
    · rw [ok] at rejected; contradiction
    · rw [ok] at step
      cases step
      obtain ⟨suffix,final,post⟩ := ih _ _ _ answers z u atCall ok hr (ag'.of_step G.runRule ok) hr solo
      exact ⟨_,final,by simpa only [List.append_assoc] using post⟩

end ProvableZdr.Mallocng.ScratchDepth.Interior
