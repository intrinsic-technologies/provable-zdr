import ProvableZdr.Llama2c.Main.Startup.StatusTranscript
import ProvableZdr.Llama2c.Main.Startup.Run

namespace ProvableZdr.Llama2c.Main.Startup.Status
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open LinuxUserProofs.Musl

abbrev replyHistory (s : KernelState) (d : Decision) : List (KernelState × Decision) := [(s,d)]

theorem history_eq (rs : (List (KernelState × Decision))) : callsObserved replyHistory rs = rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => exact congrArg (r :: ·) ih

/-- At a reached return, the initializer contract identifies the actual pending
    processors in the transcript and rules out the secure-startup endpoint. -/
theorem initEnd {s c tid launch input u rs}
    (load : LinuxUserPrelude.LoadedWith Spec.P Img.elfBytes input launch s tid) (h : Input s c)
    (stop : CallsEnd (K := Img.instrs.knows) Img.image (initLibcSpec Img.image syms)
      c [] tid replyHistory [] rs u) :
    ∃ o, ReturnThread Img.image [] o u ∧ Initialized s c o rs := by
  rcases stop with ⟨F,o,io,fn,last,stack,out,post,obs⟩ | ⟨_,_,bad,_⟩
  · rw [List.nil_append,history_eq] at obs
    subst rs
    exact ⟨o,⟨F,fn,last,stack,out⟩,initialized load h post⟩
  · exact (h.tables.plain bad.2.1).elim

/-- The progress invariant is the one certified by musl for this invocation.
    From *every* reachable residual state its complete future transcript pins
    down both past and future replies, including their saved processors. -/
structure InitProgress (s : KernelState) (c : InitLibcCall) (tid : Tid)
    (Inv : Nat → (List (KernelState × Decision)) → Thread KernelData → Prop) : Prop where
  next : CallsProgress Img.instrs.lifting tid replyHistory
    (fun rs u => ∃ o, ReturnThread Img.image [] o u ∧ Initialized s c o rs) Inv

theorem initProgress {s c tid launch input t}
    (load : LinuxUserPrelude.LoadedWith Spec.P Img.elfBytes input launch s tid)
    (tidLimit : tid.val < pidMaxLimit) (h : Input s c)
    (entry : Thread.enterFn Img.image "__init_libc" c.args c.mem [] = some t) (task : CallsTaskEntry c.mem tid) :
    ∃ Inv, InitProgress s c tid Inv ∧ Inv initBudget [] t := by
  obtain ⟨u,target,seg⟩ := Registry.initLibc.budget 31 c c.args c.mem (Nat.le_of_eq (startupSize h))
    ⟨rfl,rfl,libcOk load tidLimit h⟩ []
  obtain rfl := Option.some.inj (target.symm.trans entry)
  obtain ⟨Inv,next,_,start⟩ := seg _ Img.instrs.lifting tid task.current task.alone _ replyHistory []
  refine ⟨Inv,⟨?_⟩,start⟩
  intro n rs t live
  rcases next n rs t live with stop | move
  · exact .inl (initEnd load h stop)
  · exact .inr move

/-- The x87 word is preserved on every productive prefix with a live musl
    continuation, even before the second TLS reply. -/
theorem InitProgress.prefixStatus {s c tid Inv x t y u rs n}
    (game : InitProgress s c tid Inv) (walk : Path tid x t y u rs) (live : Inv n rs u)
    (ag : Agrees Img.instrs.lifting y) (hr : Running y tid u) (only : OnlyTask y.machine tid)
    (ready : CallsReady x.machine.external) (inside : Scope.inside t) (tidLimit : tid.val ≤ pidMaxLimit) :
    y.machine.FP87_Status = x.machine.FP87_Status ∧ CallsReady y.machine.external ∧ Scope.inside u := by
  obtain ⟨_,_,tail,_,_,_,_,_,_,init⟩ := completeOfProgress game.next n live ag hr only
  exact walk.status ready inside (fun r member => recorded init r (List.mem_append_left tail member)) tidLimit

end ProvableZdr.Llama2c.Main.Startup.Status
