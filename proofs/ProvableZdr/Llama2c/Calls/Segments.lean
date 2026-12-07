import LinuxUserProofs.VM.CallCompose

namespace ProvableZdr.Llama2c.Calls
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM

theorem budget {img : Image KernelData} {f : Sym} {S : CallsSpec true} (h : SatisfiesCalls img f S) (limit : Nat) :
    CallsBudgetAt img f S limit (callsBudget img f S limit) := by
  classical
  simpa only [callsBudget,dite_eq_left h] using (h limit).choose_spec

section
variable {img : Image KernelData} {K : Knows} {L : Lifting img K} {tid : Tid} {α : Type}
    {obs : KernelState → Decision → List α} {S : CallsSpec true} {c : S.Ctx}
    {s : List (Frame KernelData)} {base acc : List α} {t : Thread KernelData} {n b : Nat}
    {Q : List α → Thread KernelData → Prop}

abbrev Stopped (img : Image KernelData) (tid : Tid) (t : Thread KernelData) :=
  ExitThread img tid (fun _ _ => True) t ∨ HltThread img tid (fun _ => True) t

/-- Keep a syscall segment's budget and its timer-expiry invariant while
transporting each of its endpoints to a caller's postcondition. -/
theorem mapEnd {P : List α → Thread KernelData → Prop} (h : CallsSegment L tid obs P n acc t)
    (endpoints : ∀ a u, P a u → Q a u) : CallsSegment L tid obs Q n acc t := by
  simpa only [Nat.add_zero] using h.thenNext (b := 0) (fun a u p => .inl (endpoints a u p))

/-- The game keeps the running task current and alone at each actual
endpoint. A replying kernel state is tied to the resumed thread by agreement. -/
theorem taskAtEnd {P : List α → Thread KernelData → Prop} (h : CallsSegment L tid obs P n acc t)
    (initial : CallsTaskEntry t.cursor.store tid) :
    CallsSegment L tid obs (fun a u => P a u ∧ CallsTaskEntry u.cursor.store tid) n acc t := by
  obtain ⟨I,progress,stable,hi⟩ := h
  refine ⟨fun k a u => I k a u ∧ CallsTaskEntry u.cursor.store tid,?_,?_,hi,initial⟩
  · rintro k a u ⟨inv,task⟩
    rcases progress k a u inv with endpoint | ⟨r,w,rfl,step,cont⟩ |
      ⟨r,args,m,f,F,site,cont,frames,ready,rfl,keeps,step,sys,pre,every,tail⟩
    · exact .inl ⟨endpoint,task⟩
    · refine .inr (.inl ⟨r,w,rfl,step,cont,?_⟩)
      rw [thread_step_store step]
      exact task.of_tasks rfl rfl
    · refine .inr (.inr ⟨r,args,m,f,F,site,cont,frames,ready,rfl,keeps,step,sys,pre,every,?_⟩)
      intro y regs k₀ ans z w hc hz running
      refine ⟨tail y regs k₀ ans z w hc hz running,?_⟩
      rcases (every y regs k₀ hc).every ans with rejected | ⟨actual,_,accepted,_,alone,_⟩
      · rw [hz] at rejected; contradiction
      rw [hz] at accepted
      cases accepted
      obtain ⟨th,found,user⟩ := running.user
      have store := (((hc.agrees.reply hz).tasks tid _ running.position).user found user).2.2.2.2.2
      rw [store]
      exact ⟨running.current,alone⟩
  · rintro loc k a u file opened state deadline time ⟨inv,task⟩ hf ht hs
    exact ⟨stable loc k a u file opened state deadline time inv hf ht hs,task.of_tasks rfl rfl⟩

/-- Consume the caller's real return frame after an ordinary callee return.
Either terminal endpoint (exit/hlt or certified store fault) is passed through
at the same thread with the exact observations already made. -/
theorem resumeOrStop (h : CallsSegment L tid obs (CallsEnd img S c s tid obs base · · K) n acc t)
    (current : CallsTaskEntry t.cursor.store tid)
    (ret : ∀ o rs, S.post c o rs → CallsTaskEntry o.store tid → ∃ w, Thread.ret img s o = .next w ∧
      CallsSegment L tid obs Q b (base ++ callsObserved obs rs) w)
    (stop : ∀ u rs, Stopped img tid u → S.exit c tid u rs → Q (base ++ callsObserved obs rs) u)
    (fault : ∀ u rs, S.StoreFaultEvidence K img tid u → S.fault K c tid u rs → Q (base ++ callsObserved obs rs) u) :
    CallsSegment L tid obs Q (n+(b+1)) acc t := by
  apply (taskAtEnd h current).thenNext
  rintro a u ⟨end_,task⟩
  rcases end_ with ((⟨F,o,rs,hf,last,stk,out,post,rfl⟩ | ⟨st,rs,he,rfl⟩) | ⟨cert,rs,failed,rfl⟩)
  · have returning : ReturnThread img s o u := ⟨F,hf,last,stk,out⟩
    have store := body_eval_store img.code u.cursor.body u.cursor.scope u.cursor.store o.store
      (congrArg transferStore out)
    obtain ⟨w,step,next⟩ := ret o rs post (by rw [store]; exact task.of_tasks rfl rfl)
    exact .step (returning.step.trans step) next
  · exact .inl (stop u rs st he)
  · exact .inl (fault u rs cert failed)

end
end ProvableZdr.Llama2c.Calls
